-- Prove2me | Theorems.hex_db.hex_2a.Thm_DeGiorgi_moser_preMoser
-- name    : DeGiorgi.moser_preMoser
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:51:30.975307+00:00
-- url     : https://prove2.me/theorems/db2a3118-dc70-5b8d-90b1-919acd1d40ee
-- title:
--   De Giorgi: moser pre Moser
-- statement:
--   Auxiliary concentric-ball estimate for the Moser iteration.
--
--   The representative upgrade to pointwise `sup` statements is deferred to
--   Chapter 07.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/PreEstimate.lean#L92-L517
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/PreEstimate.lean#L92-L517

import Definitions.hex_41.hex_07.Def_DeGiorgi_MoserIteration_CutoffPrep_WitnessConstruction
import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moser_preMoser
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p r s : ℝ}
    (hp : 1 < p)
    (hr : 0 < r) (hrs : r < s) (hs1 : s ≤ 1)
    (hsub : IsSubsolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |max (u x) 0| ^ p)
        (Metric.ball (0 : E) s) volume) :
    IntegrableOn (fun x => |max (u x) 0| ^ (moserChi d * p))
        (Metric.ball (0 : E) r) volume ∧
      (∫ x in Metric.ball (0 : E) r,
          |max (u x) 0| ^ (moserChi d * p) ∂volume) ^
          (1 / (moserChi d * p)) ≤
        ((C_MoserAnchor d / (s - r) ^ 2) *
            (A.1.Λ * (p / (p - 1)) ^ 2 + 1)) ^ (1 / p) *
          (∫ x in Metric.ball (0 : E) s, |max (u x) 0| ^ p ∂volume) ^ (1 / p) := by sorry
