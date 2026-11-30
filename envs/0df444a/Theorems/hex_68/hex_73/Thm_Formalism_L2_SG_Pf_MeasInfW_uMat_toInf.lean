-- Prove2me | Theorems.hex_68.hex_73.Thm_Formalism_L2_SG_Pf_MeasInfW_uMat_toInf
-- name    : Formalism.L2.SG.Pf.MeasInfW.uMat_toInf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:00:25.02499+00:00
-- url     : https://prove2.me/theorems/687321fd-48ae-521a-bd77-b4b19d13d4da
-- title:
--   Meas Inf W: u Mat to Inf
-- statement:
--   The Meas Inf W construction uses the u Mat to Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/NilpotentMeasureRecursion.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/NilpotentMeasureRecursion.lean#L16-L20

import Mathlib
import Definitions.hex_95.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ConjSubMulVec
import Definitions.hex_b9.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_NilpotentMeasureRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge Formalism.L2.SG.HidaSetting
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I)

theorem Formalism.L2.SG.Pf.MeasInfW.uMat_toInf (s : I.Ginf) (v : InfinitePlace I.F) :
    uMat (s v) = (I.P v)⁻¹ * Mv I (Formalism.L2.SG.Pf.MeasInf.toInfL I hb s) v * I.P v := by sorry
