-- Prove2me | Theorems.hex_ab.hex_e2.Thm_TrapClifford_lemma_2_9
-- name    : TrapClifford.lemma_2_9
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:45.883483+00:00
-- url     : https://prove2.me/theorems/abe22ebe-19b8-5d34-bc76-bafb3438bbb4
-- title:
--   Lemma 2.9 — Algorithm 1 runs in time $O(n\log^{c+1}n+nb)$ w.o.p.
-- statement:
--   Fix an integer $c>2$. There are a circulant-multiplication circuit builder of size $O(a\log^2 a)$, a word-RAM implementation of Algorithm 1, and a constant $C_0$ such that the following holds for every base dimension $b=b(n)$ with $\lceil8\log^c n\rceil\le b\le n$ for large $n$ (in particular both parameter choices of p. 9). For every power of two $n$:
--
--   1. On input $[n,b]$, the implementation outputs the recursion tree followed by the circuit $C_{\mathrm{mult},U}$, with exactly the law of Algorithm 1.
--   2. With overwhelming probability it halts within
--   $$C_0\,(n\log^{c+1}n+nb)$$
--   steps.
--
--   Together with Lemma 2.10 this is the efficiency half of Theorem 2.7.
--
--   Differences from the source:
--   - reading: 'we assume that the initial dimension n is a sufficiently large power of 2' (p. 9) → the statement is over powers of two n; asymptotic and w.o.p. bounds are required along powers of two; reason: the standing assumption of Section 2.3 (and of Section 2.4, which reuses it)
--   - encoding: the succinct description of U ("we store only the n defining coefficients of C and the nonzero entries of E", proof of Lemma 2.6) → the word encoding Alg1Tree.encode: dense leaf blocks, circulant coefficients and the sparse list (i, j, E_ij) of nonzero entries of each E; reason: the paper fixes no encoding; a dense listing of E alone has Θ(n²) words and could not be written in the claimed time
--   - generalization: b = ⌈n^δ⌉ (standard) or b = ⌈8 log^c n⌉ (strong) → every base dimension b(n) with ⌈8 log₂^c n⌉ ≤ b(n) ≤ n for large n, given to the machine as input; reason: both parameter choices lie in this range for large n, so the statement specializes to each of them; the noise rates stay below 1/4 throughout the range
--   - encoding: Algorithm 1 and its output (U, C_mult,U) → the law alg1 n c b n of the recursion tree (uniform U°_d leaves for d ≤ b, nodes carrying the circulant coefficients c and E ← Ber(2 log₂^c n/d)^{2⌈d/2⌉×⌊d/2⌋}); C_mult,U is built from the tree with the dense leaf circuit, the sparse E circuit and a circulant-multiplication builder; reason: the paper leaves the leaf circuit and the circulant circuit unspecified ('a O(d²)-circuit', [CK91]); a block of dimension ≤ 1 is always a leaf, which only matters for b = 0
--   - reading: Algorithm 1 runs in time X → there exist a circulant-multiplication builder of size ≤ K a (⌊log₂ a⌋+1)² (as [CK91]) and a word-RAM machine whose output has exactly the law of Algorithm 1's (tree, C_mult,U) and which halts within C₀ X steps w.o.p.; reason: 'runs in time' is a property of an implementation; the paper's own circuit uses [CK91]
--   - reading: sampling time / running time of an algorithm (word RAM with Θ(log n)-bit words, footnote 2) → the number of steps of a word-RAM machine (`Machine`, word size κ(⌊log₂ n⌋+1) bits, uniformly random words) on input [n, m(n)] (samplers) or the encoded input; reason: footnote 2 fixes the model; one program for all n is the uniform reading of 'efficiently samplable'
--   - encoding: with overwhelming probability → with probability ≥ 1 − μ(n) for a negligible μ (PPADSIS.SubexpSIS.Negligible); reason: footnote 1, p. 6
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, pp. 10–11, Lemma 2.9

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_ad.hex_fe.Def_TrapClifford_Matrix_Trapdoored
import Definitions.hex_20.hex_33.Def_TrapClifford_Matrix_Constructions

set_option autoImplicit false

open scoped ENNReal
open Matrix

namespace TrapClifford

/-- **Lemma 2.9** (Hhan–Lee, arXiv:2610.01848v1, p. 10). Algorithm 1 runs in time
`O(n log^{c+1} n + nb)` with overwhelming probability. Formally: for every integer `c > 2` there
are a circulant-multiplication circuit builder of size `O(a log² a)` ([CK91]) and a word-RAM
implementation of Algorithm 1 (input `[n, b]`) whose output — the recursion tree followed by the
circuit `C_mult,U` — has exactly the law of Algorithm 1 for every power of two `n`, and which
halts within `C₀ (n log^{c+1} n + n b)` steps with overwhelming probability, for every base
dimension `⌈8 log^c n⌉ ≤ b ≤ n` (both parameter choices of p. 9). -/
theorem lemma_2_9 (F : Type) [Field F] [Fintype F] [DecidableEq F] (c : ℕ) (hc : 2 < c) :
    ∃ (K : ℕ) (circMul : CircMulBuilder F) (P : Machine) (C₀ : ℕ),
      CircMulCorrect circMul ∧ CircMulSize K circMul ∧
      ∀ b : ℕ → ℕ, (∃ N : ℕ, ∀ n ≥ N, ⌈8 * Real.logb 2 n ^ c⌉₊ ≤ b n ∧ b n ≤ n) →
        (∀ n : ℕ, IsPow2 n → ∀ t : Alg1Tree F,
          prob P.prog (wordSize P.κ n) [n, b n]
              (· = t.encode ++ (t.multCircuit circMul).encode) = alg1 n c (b n) n t) ∧
        ∃ μ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible μ ∧ ∀ n : ℕ, IsPow2 n →
          1 - μ n ≤ (P.probWithin n [n, b n]
            ⌊(C₀ : ℝ) * (n * Real.logb 2 n ^ (c + 1) + n * b n)⌋₊ (fun _ => True)).toReal := by sorry

end TrapClifford
