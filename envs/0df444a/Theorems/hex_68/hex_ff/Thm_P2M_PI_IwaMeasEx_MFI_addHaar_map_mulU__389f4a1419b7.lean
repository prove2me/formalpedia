-- Prove2me | Theorems.hex_68.hex_ff.Thm_P2M_PI_IwaMeasEx_MFI_addHaar_map_mulU__389f4a1419b7
-- name    : P2M_PI_IwaMeasEx_MFI_addHaar_map_mulU__389f4a1419b7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:11:00.081632+00:00
-- url     : https://prove2.me/theorems/68ff6024-e4f2-5c4e-8c37-d70713bf779b
-- title:
--   P2 M PI Iwa Meas Ex MFI add Haar map mul U  389f4a1419b7: P2 M PI Iwa Meas Ex MFI add Haar map mul U  389f4a1419b7
-- statement:
--   The P2 M PI Iwa Meas Ex MFI add Haar map mul U  389f4a1419b7 construction uses the P2 M PI Iwa Meas Ex MFI add Haar map mul U  389f4a1419b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/LocallyCompactAEf.lean#L112-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/LocallyCompactAEf.lean#L112-L123

import Definitions.hex_12.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MeasureEqRelIndexMul
import Definitions.hex_60.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RelIndexUH
import Definitions.hex_8e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LeviSizesMeasurable
import Definitions.hex_bc.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LocallyCompactAEf
import Theorems.hex_55.hex_44.Thm_PI_IwaMeasEx_MF_haar_map_eq_relIndex
import Theorems.hex_b7.hex_53.Thm_PI_IwaMeasEx_MF_measure_eq_relIndex_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.MFI
open MeasureTheory Measure NumberField
open scoped ENNReal NNReal TensorProduct
open Formalism.MainNotions.S Formalism.L2.S.S7.GLOne PI.IwaMeasEx.Nrm
variable (I : AutInst)
attribute [local instance] AfT.tAf Nrm.topRing Nrm.t2 Nrm.mAf Nrm.borel_mAf
attribute [local instance] locallyCompact_AEf

theorem P2M_PI_IwaMeasEx_MFI_addHaar_map_mulU__389f4a1419b7 (u : (AEf I)ˣ) :
    (addHaar : Measure (AEf I)).map (mulU I u) = ENNReal.ofReal (nrmF I u)⁻¹ • addHaar := by sorry

alias «PI».«IwaMeasEx».«MFI».«addHaar_map_mulU'» := P2M_PI_IwaMeasEx_MFI_addHaar_map_mulU__389f4a1419b7
