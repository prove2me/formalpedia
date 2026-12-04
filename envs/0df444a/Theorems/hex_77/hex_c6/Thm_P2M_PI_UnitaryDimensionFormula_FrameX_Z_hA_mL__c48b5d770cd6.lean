-- Prove2me | Theorems.hex_77.hex_c6.Thm_P2M_PI_UnitaryDimensionFormula_FrameX_Z_hA_mL__c48b5d770cd6
-- name    : P2M_PI_UnitaryDimensionFormula_FrameX_Z_hA_mL__c48b5d770cd6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:26:10.734555+00:00
-- url     : https://prove2.me/theorems/77c6ebc6-361c-598f-ba4d-0771a90bd29c
-- title:
--   P2 M PI Unitary Dimension Formula Frame X Z h A m L  c48b5d770cd6: P2 M PI Unitary Dimension Formula Frame X Z h A m L  c48b5d770cd6
-- statement:
--   The P2 M PI Unitary Dimension Formula Frame X Z h A m L  c48b5d770cd6 construction uses the P2 M PI Unitary Dimension Formula Frame X Z h A m L  c48b5d770cd6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxDcvFrame.lean#L243-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxDcvFrame.lean#L243-L246

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
  PI.UnitaryDimensionFormula.unitaryCongruence PI.UnitaryDimensionFormula.NormCutK
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.FrameX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
variable {X}
variable (hJ : IdxDJacE) {e : Af X.B.I.F} (hE : EgProp X.B.I.F X.B.g e) (u : D.what₂.Word)
include hJ hE
omit hJ hE

theorem P2M_PI_UnitaryDimensionFormula_FrameX_Z_hA_mL__c48b5d770cd6 {d w : VA X.B.I} (hd : d ∈ mL X.B.I X.B.g) (hw : w ∈ X.B.I.Lf) :
    ZMod' X.B.I X.B.g (hA X.B.I w d) := by sorry

alias «PI».«UnitaryDimensionFormula».«FrameX».«Z_hA_mL'» := P2M_PI_UnitaryDimensionFormula_FrameX_Z_hA_mL__c48b5d770cd6
