-- Prove2me | Theorems.hex_b3.hex_5c.Thm_IncoherentPurity_Adaptive_squared_likelihood_bound
-- name    : IncoherentPurity.Adaptive.squared_likelihood_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:06:53.017797+00:00
-- url     : https://prove2.me/theorems/b35ca18d-6848-4c04-b100-3b2a3c90371b
-- title:
--   Bound on the squared Gaussian-averaged likelihood
-- statement:
--   **Bound on the squared Gaussian-averaged likelihood.**
--
--   Let $(B_j)$ be an orthonormal basis of the traceless Hermitian $d\times d$ matrices, and let $z_i$, for $i\in T$, satisfy $I+\sum_jz_{i,j}B_j\succeq0$. Suppose $\bigl|\sum_{i\in T}z_i\bigr|\le\kappa$ and $8vd(|T|+\kappa)\le1$, with $v>0$. Then for $\theta\sim N(0,vI)$,
--   $$\mathbb E_\theta\prod_{i\in T}\bigl(1+\langle z_i,\theta\rangle\bigr)^2\le\exp\bigl(4v\kappa^2+2vd^2|T|\bigr).$$
--
--   The proof combines four ingredients:
--
--   - the elementary inequality $(1+y)^2\le e^{2y+y^2}$;
--   - Cauchy–Schwarz;
--   - the Gaussian moment generating function;
--   - the bound $\|\sum_iz_iz_i^\top\|_{\mathrm{op}}\le d(|T|+\kappa)$, which comes from positivity.
--
--   The estimate controls the truncation error when the Gaussian prior is restricted to valid quantum states in Chen–Huang–Li–Liu's lower bound.
-- source:
--   Chen, Huang, Li, Liu, arXiv:2204.07155v2, Claim 6.11 (pp.18-19)

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- CLHL22 Claim 6.11 (pp.18–19): `L(x,x) = E_θ ∏ (1 + ⟨zᵢ,θ⟩)²` is at most
`exp(4 v |K|² + 2 v d² |T|)` (via `(1+y)² ≤ e^{2y+y²}`, Cauchy–Schwarz, the Gaussian MGF of
`⟨K,θ⟩`, and `E e^{2θᵀQθ} ≤ e^{4v tr Q}` for `Q = Σ zᵢzᵢᵀ` with `4v‖Q‖_op ≤ 1/2`,
where `‖Q‖_op ≤ d(|T| + |K|)` and `tr Q ≤ d²|T|` by PSD-ness of `I + Σ zᵢⱼBⱼ`). -/
theorem squared_likelihood_bound {d : ℕ} (hd : 0 < d) (E : Encoding d) (v κ : ℝ) (hv : 0 < v)
    (hκ : 0 ≤ κ) (T : Finset ℕ) (z : ℕ → Vec (gaussDim d))
    (hz : ∀ i ∈ T, ((1 : Op d) + perturbation E (z i)).PosSemidef)
    (hK : normSq (∑ i ∈ T, z i) ≤ κ ^ 2) (hsmall : 8 * v * d * (T.card + κ) ≤ 1) :
  ∫ θ, (∏ i ∈ T, (1 + dot (z i) θ)) ^ 2 ∂gaussianPrior (gaussDim d) v ≤
    Real.exp (4 * v * κ ^ 2 + 2 * v * (d : ℝ) ^ 2 * T.card) := by
  sorry

end IncoherentPurity.Adaptive
