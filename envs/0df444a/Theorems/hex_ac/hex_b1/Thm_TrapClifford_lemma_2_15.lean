-- Prove2me | Theorems.hex_ac.hex_b1.Thm_TrapClifford_lemma_2_15
-- name    : TrapClifford.lemma_2_15
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:46.371826+00:00
-- url     : https://prove2.me/theorems/acb10dae-8103-5ab7-885c-d44273ac158f
-- title:
--   Lemma 2.15 — Algorithms 2 and 3 run in time $O(n\log^{c+1}n+nb)$ w.o.p.
-- statement:
--   Fix an integer $c>2$, and let $b$ be any base dimension with $\lceil8\log^c n\rceil\le b\le n$ for large $n$. Let $n$ range over powers of two.
--
--   1. **Algorithm 2.** For every circulant-multiplication builder of size $O(a\log^2a)$ there are a word-RAM machine and a constant $C_0$ with the following property, for every invertible diagonal matrix $D$. The machine reads $[n,b]$, the tree and the circuit $C_{\mathrm{mult},U}$ sampled by Algorithm 1, and $D$; it outputs Algorithm 2's circuit $C_{\mathrm{inv},U^*}$ for $U^*=U+D$. With overwhelming probability over Algorithm 1's sample (uniformly in $D$), it does so within $C_0(n\log^{c+1}n+nb)$ steps.
--   2. **Algorithm 3.** There are a circulant-multiplication builder of size $O(a\log^2a)$, a word-RAM machine and a constant $C_0$ such that the machine samples exactly the law of Algorithm 3 (tree, $D$, $C_{\mathrm{mult},U^*}$, $C_{\mathrm{inv},U^*}$) and, with overwhelming probability, halts within $C_0(n\log^{c+1}n+nb)$ steps.
--
--   Differences from the source:
--   - reading: 'we assume that the initial dimension n is a sufficiently large power of 2' (p. 9) → the statement is over powers of two n; asymptotic and w.o.p. bounds are required along powers of two; reason: the standing assumption of Section 2.3 (and of Section 2.4, which reuses it)
--   - encoding: the succinct description of U ("we store only the n defining coefficients of C and the nonzero entries of E", proof of Lemma 2.6) → the word encoding Alg1Tree.encode: dense leaf blocks, circulant coefficients and the sparse list (i, j, E_ij) of nonzero entries of each E; reason: the paper fixes no encoding; a dense listing of E alone has Θ(n²) words and could not be written in the claimed time
--   - generalization: b = ⌈n^δ⌉ (standard) or b = ⌈8 log^c n⌉ (strong) → every base dimension b(n) with ⌈8 log₂^c n⌉ ≤ b(n) ≤ n for large n, given to the machine as input; reason: both parameter choices lie in this range for large n, so the statement specializes to each of them; the noise rates stay below 1/4 throughout the range
--   - encoding: Algorithm 1 and its output (U, C_mult,U) → the law alg1 n c b n of the recursion tree (uniform U°_d leaves for d ≤ b, nodes carrying the circulant coefficients c and E ← Ber(2 log₂^c n/d)^{2⌈d/2⌉×⌊d/2⌋}); C_mult,U is built from the tree with the dense leaf circuit, the sparse E circuit and a circulant-multiplication builder; reason: the paper leaves the leaf circuit and the circulant circuit unspecified ('a O(d²)-circuit', [CK91]); a block of dimension ≤ 1 is always a leaf, which only matters for b = 0
--   - reading: Algorithm 2 runs in time X for any invertible diagonal D, w.o.p. over the input sampled by Algorithm 1 → for every circulant builder of size O(a log² a), one machine that, w.o.p. over the tree and for every invertible D, outputs Algorithm 2's circuit within C₀ X steps on every random tape; reason: the input (U, C_mult,U) contains the builder's circuits, which Algorithm 2 copies
--   - reading: Algorithm 3 runs in time X w.o.p. → a builder of size O(a log² a) and a machine sampling exactly Algorithm 3's output law, halting within C₀ X steps w.o.p.; reason: as in Lemma 2.9
--   - reading: sampling time / running time of an algorithm (word RAM with Θ(log n)-bit words, footnote 2) → the number of steps of a word-RAM machine (`Machine`, word size κ(⌊log₂ n⌋+1) bits, uniformly random words) on input [n, m(n)] (samplers) or the encoded input; reason: footnote 2 fixes the model; one program for all n is the uniform reading of 'efficiently samplable'
--   - encoding: with overwhelming probability → with probability ≥ 1 − μ(n) for a negligible μ (PPADSIS.SubexpSIS.Negligible); reason: footnote 1, p. 6
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, p. 13, Lemma 2.15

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

/-- **Lemma 2.15** (Hhan–Lee, arXiv:2610.01848v1, p. 13). (1) Algorithm 2 runs in time
`O(n log^{c+1} n + nb)` with overwhelming probability over the input sampled by Algorithm 1, for
any invertible diagonal matrix `D`: a word-RAM implementation reads `[n, b]`, the tree, the
circuit `C_mult,U` and `D`, and outputs `C_inv,U*`. (2) The same running-time bound holds for
Algorithm 3 with overwhelming probability: a word-RAM implementation samples exactly the law of
Algorithm 3 (tree, `D`, `C_mult,U*`, `C_inv,U*`). Both for every base dimension
`⌈8 log^c n⌉ ≤ b ≤ n` and `n` a power of two. -/
theorem lemma_2_15 (F : Type) [Field F] [Fintype F] [DecidableEq F] (c : ℕ) (hc : 2 < c) :
    (∀ (K : ℕ) (circMul : CircMulBuilder F), CircMulSize K circMul →
      ∃ (P : Machine) (C₀ : ℕ), ∀ b : ℕ → ℕ,
        (∃ N : ℕ, ∀ n ≥ N, ⌈8 * Real.logb 2 n ^ c⌉₊ ≤ b n ∧ b n ≤ n) →
        ∃ μ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible μ ∧ ∀ n : ℕ, IsPow2 n →
          ∀ D : Fin n → F, (∀ i, D i ≠ 0) →
            1 - μ n ≤ ((alg1 n c (b n) n).toOuterMeasure {t |
              P.probWithin n ([n, b n] ++ t.encode ++ (t.multCircuit circMul).encode ++ encVec D)
                ⌊(C₀ : ℝ) * (n * Real.logb 2 n ^ (c + 1) + n * b n)⌋₊
                (· = (t.invCircuit circMul (diagExt D)).encode) = 1}).toReal) ∧
    (∃ (K : ℕ) (circMul : CircMulBuilder F) (P : Machine) (C₀ : ℕ),
      CircMulCorrect circMul ∧ CircMulSize K circMul ∧
      ∀ b : ℕ → ℕ, (∃ N : ℕ, ∀ n ≥ N, ⌈8 * Real.logb 2 n ^ c⌉₊ ≤ b n ∧ b n ≤ n) →
        (∀ n : ℕ, IsPow2 n → ∀ (t : Alg1Tree F) (D : Fin n → F),
          prob P.prog (wordSize P.κ n) [n, b n]
              (· = t.encode ++ encVec D ++ (t.multStarCircuit circMul (diagExt D)).encode ++
                (t.invCircuit circMul (diagExt D)).encode) = alg3 n c (b n) (t, D)) ∧
        ∃ μ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible μ ∧ ∀ n : ℕ, IsPow2 n →
          1 - μ n ≤ (P.probWithin n [n, b n]
            ⌊(C₀ : ℝ) * (n * Real.logb 2 n ^ (c + 1) + n * b n)⌋₊ (fun _ => True)).toReal) := by sorry

end TrapClifford
