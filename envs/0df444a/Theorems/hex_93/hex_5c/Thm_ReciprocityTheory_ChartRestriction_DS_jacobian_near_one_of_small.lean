-- Prove2me | Theorems.hex_93.hex_5c.Thm_ReciprocityTheory_ChartRestriction_DS_jacobian_near_one_of_small
-- name    : ReciprocityTheory.ChartRestriction.DS.jacobian_near_one_of_small
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:32:56.91809+00:00
-- url     : https://prove2.me/theorems/935c0b32-120c-5151-b012-eeab8fdc3c4f
-- title:
--   DS: jacobian near one of small
-- statement:
--   The DS construction uses the jacobian near one of small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/JacobianNearOneOfSmall.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/JacobianNearOneOfSmall.lean#L31-L47

import Definitions.hex_60.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KdMeasImageProd
import Definitions.hex_a7.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntMuCD
import Definitions.hex_2f.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_ContinuousMatrixExpCompact
import Definitions.hex_70.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_JacobianNearOneOfSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.jacobian_near_one_of_small (ε : Fin n → Bool) (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ C : Set (PCoord ε → ℂ), MeasurableSet C → (∀ z ∈ C, ‖z‖ < δ) →
      (∫⁻ z in C, ENNReal.ofReal (Jac z)) ≤ ENNReal.ofReal (1 + η) * volume C ∧
        ENNReal.ofReal (1 - η) * volume C ≤ ∫⁻ z in C, ENNReal.ofReal (Jac z) := by sorry
