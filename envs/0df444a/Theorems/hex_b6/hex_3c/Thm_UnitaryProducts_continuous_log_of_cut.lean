-- Prove2me | Theorems.hex_b6.hex_3c.Thm_UnitaryProducts_continuous_log_of_cut
-- name    : UnitaryProducts.continuous_log_of_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:05:55.656392+00:00
-- url     : https://prove2.me/theorems/b63c2209-4661-5d42-bab0-2d8ce2a531be
-- title:
--   Unitary Products: continuous log of cut
-- statement:
--   A continuously moving cut outside the spectrum selects the continuous open-interval logarithm:
--   if $e^{-i\alpha(s)}$ is never an eigenvalue of $W(s)$, there is a continuous Hermitian $G$ with
--   $e^{-iG(s)} = W(s)$ and $\|G(s) - (\alpha(s) + \pi)\| < \pi$, so that the spectrum of $G(s)$ lies
--   in $(\alpha(s), \alpha(s) + 2\pi)$ (§4.3, "cutting at $\alpha(s)$ selects a logarithm
--   with spectrum in $(\alpha(s),\alpha(s)+2\pi)$").
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedCircularBand.lean#L126-L178
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedCircularBand.lean#L126-L178

module
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real NormedSpace Filter
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.continuous_log_of_cut {X : Type*} [TopologicalSpace X] [NeZero d]
    (W : X → unitary 𝕄) (α : X → ℝ) (hW : Continuous W) (hα : Continuous α)
    (hcut : ∀ s, Complex.exp (-I * (α s : ℂ)) ∉ spectrum ℂ (W s : 𝕄)) :
    ∃ G : X → 𝕄, Continuous G ∧ (∀ s, (G s).IsHermitian) ∧
      ∀ s, evol (G s) 1 = (W s:𝕄) ∧ ‖G s-((α s+π:ℝ):ℂ) • 1‖ < π := by sorry
