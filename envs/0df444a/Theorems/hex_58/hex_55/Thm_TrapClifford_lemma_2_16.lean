-- Prove2me | Theorems.hex_58.hex_55.Thm_TrapClifford_lemma_2_16
-- name    : TrapClifford.lemma_2_16
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:48.794003+00:00
-- url     : https://prove2.me/theorems/5855d1bf-725b-510d-9543-38219fdeb1a0
-- title:
--   Lemma 2.16 — $C_{\mathrm{inv},U^*}$ computes $(U^*)^{-1}$; size $O(n\log^{c+1}n+nb)$ w.o.p.
-- statement:
--   1. **Correctness.** Let the circulant-multiplication builder be correct. Let $U$ be described by a tree output by Algorithm 1 (any initial dimension, $c$, $b$ and block dimension $d$), and let $D$ be a diagonal matrix with nonzero entries. Then Algorithm 2's circuit $C_{\mathrm{inv},U^*}$ computes
--   $$y\mapsto(U+D)^{-1}y .$$
--   2. **Size.** Fix an integer $c>2$ and a builder of size $O(a\log^2a)$. There is $C_0$ such that, for every base dimension $\lceil8\log^c n\rceil\le b\le n$ and with overwhelming probability over the tree sampled by Algorithm 1 ($n$ a power of two), the circuit has at most $C_0(n\log^{c+1}n+nb)$ gates for every $D$.
--
--   Differences from the source:
--   - reading: 'we assume that the initial dimension n is a sufficiently large power of 2' (p. 9) → the statement is over powers of two n; asymptotic and w.o.p. bounds are required along powers of two; reason: the standing assumption of Section 2.3 (and of Section 2.4, which reuses it)
--   - generalization: b = ⌈n^δ⌉ (standard) or b = ⌈8 log^c n⌉ (strong) → every base dimension b(n) with ⌈8 log₂^c n⌉ ≤ b(n) ≤ n for large n, given to the machine as input; reason: both parameter choices lie in this range for large n, so the statement specializes to each of them; the noise rates stay below 1/4 throughout the range
--   - encoding: Algorithm 1 and its output (U, C_mult,U) → the law alg1 n c b n of the recursion tree (uniform U°_d leaves for d ≤ b, nodes carrying the circulant coefficients c and E ← Ber(2 log₂^c n/d)^{2⌈d/2⌉×⌊d/2⌋}); C_mult,U is built from the tree with the dense leaf circuit, the sparse E circuit and a circulant-multiplication builder; reason: the paper leaves the leaf circuit and the circulant circuit unspecified ('a O(d²)-circuit', [CK91]); a block of dimension ≤ 1 is always a leaf, which only matters for b = 0
--   - generalization: the circulant multiplication of [CK91] → every correct builder (part 1) and every builder of size ≤ K a (⌊log₂ a⌋+1)² (part 2); reason: [CK91]'s circuit is one such builder
--   - generalization: every input satisfying the requirements of Algorithm 2 (initial dimension n) → every tree in the support of Algorithm 1 for any parameters and any block dimension d; reason: the induction on d in the proof covers every block; the source's case is d = n
--   - reading: C_{f,M} 'can be evaluated in time T on every input' → C_{f,M} is a linear arithmetic circuit over F_q (gates x+y and c·x) with at most T gates; reason: Remark 2.12: every trapdoor circuit of the paper is linear; the proofs bound circuit size, and a size-s linear circuit is evaluated in O(s) steps
--   - encoding: with overwhelming probability → with probability ≥ 1 − μ(n) for a negligible μ (PPADSIS.SubexpSIS.Negligible); reason: footnote 1, p. 6
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, p. 13, Lemma 2.16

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

/-- **Lemma 2.16** (Hhan–Lee, arXiv:2610.01848v1, p. 13). For every input satisfying the
requirements of Algorithm 2 — a tree `(U, C_mult,U)` output by Algorithm 1 and an invertible
diagonal matrix `D` — the constructed circuit `C_inv,U*` computes `y ↦ (U + D)⁻¹ y`. With
overwhelming probability over the input sampled by Algorithm 1 (`n` a power of two, every base
dimension `⌈8 log^c n⌉ ≤ b ≤ n`), its size is `O(n log^{c+1} n + nb)` for every `D`. -/
theorem lemma_2_16 (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    (∀ circMul : CircMulBuilder F, CircMulCorrect circMul →
      ∀ (n c b d : ℕ) (t : Alg1Tree F), t ∈ (alg1 n c b d).support →
        ∀ D : ℕ → F, (∀ i < d, D i ≠ 0) →
          (t.invCircuit circMul D).Computes
            (t.mat d + Matrix.diagonal fun i : Fin d => D i)⁻¹) ∧
    (∀ c : ℕ, 2 < c → ∀ (K : ℕ) (circMul : CircMulBuilder F), CircMulSize K circMul →
      ∃ C₀ : ℕ, ∀ b : ℕ → ℕ, (∃ N : ℕ, ∀ n ≥ N, ⌈8 * Real.logb 2 n ^ c⌉₊ ≤ b n ∧ b n ≤ n) →
        ∃ μ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible μ ∧ ∀ n : ℕ, IsPow2 n →
          1 - μ n ≤ ((alg1 n c (b n) n).toOuterMeasure {t | ∀ D : ℕ → F,
            ((t.invCircuit circMul D).size : ℝ) ≤
              C₀ * (n * Real.logb 2 n ^ (c + 1) + n * b n)}).toReal) := by sorry

end TrapClifford
