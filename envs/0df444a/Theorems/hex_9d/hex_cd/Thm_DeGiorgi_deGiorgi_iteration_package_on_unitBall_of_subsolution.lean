-- Prove2me | Theorems.hex_9d.hex_cd.Thm_DeGiorgi_deGiorgi_iteration_package_on_unitBall_of_subsolution
-- name    : DeGiorgi.deGiorgi_iteration_package_on_unitBall_of_subsolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:34:57.814707+00:00
-- url     : https://prove2.me/theorems/9dcd4ea5-82e2-5d1c-ad3d-05ba152ffbc1
-- title:
--   De Giorgi: de Giorgi iteration package on unit Ball of subsolution
-- statement:
--   The De Giorgi construction uses the de Giorgi iteration package on unit Ball of subsolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L385-L881
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L385-L881

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.deGiorgi_iteration_package_on_unitBall_of_subsolution
    (hd : 2 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsub : IsSubsolution A u) :
    0 < K_DeGiorgi_subsolution d A ∧
      ∀ {lamStar : ℝ}, 0 < lamStar →
        IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
          (Metric.ball (0 : E) (1 / 2 : ℝ)) volume ∧
        (∀ n,
          IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
            (Metric.ball (0 : E) (deGiorgiRadius n)) volume) ∧
        (∀ n,
          deGiorgiEnergySeq u (0 : E) lamStar (n + 1) ≤
            K_DeGiorgi_subsolution d A /
              ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
                (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
              deGiorgiEnergySeq u (0 : E) lamStar n ^ (1 + 2 / (d : ℝ))) := by sorry
