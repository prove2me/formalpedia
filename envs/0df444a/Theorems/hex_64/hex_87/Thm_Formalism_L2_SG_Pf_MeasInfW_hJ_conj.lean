-- Prove2me | Theorems.hex_64.hex_87.Thm_Formalism_L2_SG_Pf_MeasInfW_hJ_conj
-- name    : Formalism.L2.SG.Pf.MeasInfW.hJ_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:46:33.813615+00:00
-- url     : https://prove2.me/theorems/648715e7-5c7d-5096-a000-40364f4f7343
-- title:
--   Meas Inf W: h J conj
-- statement:
--   The Meas Inf W construction uses the h J conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/ConjSubMulVec.lean#L127-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/ConjSubMulVec.lean#L127-L136

import Mathlib
import Definitions.hex_bc.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasureIsomorphismAtInfinity
import Definitions.hex_95.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ConjSubMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst)

theorem Formalism.L2.SG.Pf.MeasInfW.hJ_conj (v : InfinitePlace I.F) (a b : Fin I.n → ℂ) :
    Formalism.L2.SG.HidaSetting.hJ (I.ε v) ((I.P v)⁻¹ *ᵥ a) ((I.P v)⁻¹ *ᵥ b) = Bv I v a b := by sorry
