-- Prove2me | Theorems.hex_a9.hex_6f.Thm_RandomizedPF_lemma_1_mixing
-- name    : RandomizedPF.lemma_1_mixing
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:56.602129+00:00
-- url     : https://prove2.me/theorems/a96fc975-6ada-5bd8-808a-e7802a36d597
-- title:
--   Lemma 1 (mixing lemma [13, 22]): $\|\sum_jp_j\mathcal U_j-\mathcal V\|_\diamond\le a^2+2b$
-- statement:
--   Let $V$ and $U_j$ ($j$ in a finite index set) be unitary $n\times n$ matrices with channels $\mathcal V:\rho\mapsto V\rho V^\dagger$, $\mathcal U_j:\rho\mapsto U_j\rho U_j^\dagger$, and let $p_j>0$ with $\sum_jp_j=1$. If (i) $\|U_j-V\|\le a$ for all $j$ and (ii) $\|\sum_jp_jU_j-V\|\le b$ (spectral norm), then the average evolution $\mathcal E=\sum_jp_j\mathcal U_j$ satisfies $\|\mathcal E-\mathcal V\|_\diamond\le a^2+2b$.
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Matrix n n ℂ for a finite basis type n; reason: H ≅ ℂ^n; same operators
--   - reading: a collection {U_j}, {p_j} with Σ_j p_j = 1 → families indexed by a finite type ι; reason: the paper writes plain sums Σ_j with no convergence condition, so the collection is read as finite (Campbell's and Hastings' mixing lemma is for finite ensembles, and every use in the paper is finite, with 2 or L! unitaries)
--   - encoding: the channel associated with a unitary U → unitaryChannel U : ρ ↦ U ρ U† (ℂ-linear map); reason: same map
--   - encoding: ‖E‖_⋄ = max{‖(E ⊗ 1_H)(Y)‖₁ : ‖Y‖₁ ≤ 1} (14) → published RandomDimReduction.Channel.diamond of the map: reference on the left, value in [0,∞]; the bound is compared through ENNReal.ofReal; reason: swapping the tensor factors is a unitary conjugation and preserves trace norms; the supremum is finite and attained for linear maps; the right-hand sides are nonnegative
-- source:
--   arXiv:1805.08385v2, Lemma 1, p. 5

import Mathlib
import Definitions.hex_ee.hex_b6.Def_RandomizedPF_WordExpansion
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

noncomputable section

open scoped Matrix Nat ENNReal

namespace RandomizedPF

/-- Lemma 1 (mixing lemma [13, 22]), arXiv:1805.08385v2, p. 5. Let `V` and `U_j` be unitary,
`p_j > 0` with `∑_j p_j = 1`, `‖U_j − V‖ ≤ a` for all `j` and `‖∑_j p_j U_j − V‖ ≤ b`. Then the
channel `E = ∑_j p_j Ad U_j` satisfies `‖E − Ad V‖_⋄ ≤ a² + 2b` (unhalved diamond norm, Eq. (14)). -/
theorem lemma_1_mixing {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι]
    (V : Matrix n n ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ)
    (U : ι → Matrix n n ℂ) (hU : ∀ j, U j ∈ Matrix.unitaryGroup n ℂ)
    (p : ι → ℝ) (hp : ∀ j, 0 < p j) (hp1 : ∑ j, p j = 1) (a b : ℝ)
    (ha : ∀ j, specNorm (U j - V) ≤ a)
    (hb : specNorm ((∑ j, (p j : ℂ) • U j) - V) ≤ b) :
    RandomDimReduction.Channel.diamond
        ⇑((∑ j, (p j : ℂ) • unitaryChannel (U j)) - unitaryChannel V) ≤
      ENNReal.ofReal (a ^ 2 + 2 * b) := by sorry

end RandomizedPF
