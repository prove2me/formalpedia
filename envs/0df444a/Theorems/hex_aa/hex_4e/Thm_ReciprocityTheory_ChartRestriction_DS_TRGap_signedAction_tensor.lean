-- Prove2me | Theorems.hex_aa.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_signedAction_tensor
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.signedAction_tensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:35:23.025536+00:00
-- url     : https://prove2.me/theorems/aa4e8faf-7ee0-5d83-8185-92bd23471493
-- title:
--   TRGap: signed Action tensor
-- statement:
--   The TRGap construction uses the signed Action tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/SignedActionTensor.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/SignedActionTensor.lean#L47-L52

import Definitions.hex_88.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_CoordSpan
import Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
import Definitions.hex_87.hex_4a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_SignedActionTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.signedAction_tensor (ε : Fin n → Bool) (a b : Fin n) :
    sgE ε (cpT (N := W) (n := n)) cmT a b = LinearMap.lTensor W (sgE ε cpFock cmFock a b) := by sorry
