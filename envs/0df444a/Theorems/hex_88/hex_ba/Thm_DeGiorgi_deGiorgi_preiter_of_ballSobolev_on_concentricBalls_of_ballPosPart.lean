-- Prove2me | Theorems.hex_88.hex_ba.Thm_DeGiorgi_deGiorgi_preiter_of_ballSobolev_on_concentricBalls_of_ballPosPart
-- name    : DeGiorgi.deGiorgi_preiter_of_ballSobolev_on_concentricBalls_of_ballPosPart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:24:52.65717+00:00
-- url     : https://prove2.me/theorems/88ba4f82-63e8-5fa1-adf9-e8eb5fc06ddb
-- title:
--   De Giorgi: de Giorgi preiter of ball Sobolev on concentric Balls of ball Pos Part
-- statement:
--   PDE-facing De Giorgi pre-iteration wrapper on concentric balls.
--
--   This theorem packages the bookkeeping step that combines:
--
--   - a localized De Giorgi energy estimate at level `θ`,
--   - a Sobolev/Hölder interpolation input for level `λ`,
--   - and the Chebyshev bound already proved in this chapter.
--
--   The local Sobolev/Hölder interpolation theorem is kept as an explicit
--   hypothesis `hsob`; it can be discharged by a dedicated local Sobolev theorem
--   without changing the statement itself.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/PreIteration.lean#L47-L103
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/PreIteration.lean#L47-L103

import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.deGiorgi_preiter_of_ballSobolev_on_concentricBalls_of_ballPosPart
    {u η : E → ℝ} {x₀ : E} {r s θ lam Csob Cη : ℝ}
    (hd : 0 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball x₀ s))
    (hr : 0 < r) (hrs : r < s)
    (hθl : θ < lam)
    (hCsob : 0 ≤ Csob)
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hwθ : MemW1pWitness 2 (positivePartSub u θ) (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_eq_one : ∀ x ∈ Metric.ball x₀ r, η x = 1)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s)
    (hsob :
      ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
        Csob * (∫ x in Metric.ball x₀ r, ‖hwθ.weakGrad x‖ ^ 2 ∂volume) *
          ((volume.restrict (Metric.ball x₀ s)).real {x | lam < u x}) ^ (2 / (d : ℝ))) :
    ∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2 ∂volume ≤
      Csob * (4 * ellipticityRatio A * Cη ^ 2) *
        ((((lam - θ) ^ 2)⁻¹ *
            ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume) ^ (2 / (d : ℝ))) *
          ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2 ∂volume := by sorry
