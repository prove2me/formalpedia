-- Prove2me | Theorems.hex_91.hex_1e.Thm_GlobalTheory_IwConst_nrm_sub_proj_le
-- name    : GlobalTheory.IwConst.nrm_sub_proj_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:53:54.082126+00:00
-- url     : https://prove2.me/theorems/911ef63e-cc0e-5c52-96dc-cb62360ff4b2
-- title:
--   Iw Const: nrm sub proj le
-- statement:
--   The Iw Const construction uses the nrm sub proj le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHsBall.lean#L248-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHsBall.lean#L248-L256

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.IwConst
variable {n d : ℕ}

theorem GlobalTheory.IwConst.nrm_sub_proj_le {E : Fin d → Matrix (Fin n) (Fin n) ℂ} (h : IsON E) (X : Matrix (Fin n) (Fin n) ℂ)
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y ∈ Submodule.span ℝ (Set.range E)) :
    nrm (X - cmb E (crd E X)) ≤ nrm (X - Y) := by sorry
