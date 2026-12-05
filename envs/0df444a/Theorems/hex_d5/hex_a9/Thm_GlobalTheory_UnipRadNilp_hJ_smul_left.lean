-- Prove2me | Theorems.hex_d5.hex_a9.Thm_GlobalTheory_UnipRadNilp_hJ_smul_left
-- name    : GlobalTheory.UnipRadNilp.hJ_smul_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:45.854789+00:00
-- url     : https://prove2.me/theorems/d5a9a50c-7354-583c-bfd1-40f77ad2e5e8
-- title:
--   Unip Rad Nilp: h J smul left
-- statement:
--   The Unip Rad Nilp construction uses the h J smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPlaceFlagUnipotentRadicalIsUnipotent.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPlaceFlagUnipotentRadicalIsUnipotent.lean#L22-L23

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NGClosed
import Definitions.hex_6b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFlagUnipotentRadicalIsUnipotent
import Theorems.hex_75.hex_fa.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_smul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.UnipRadNilp
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
variable {n r : ℕ}

theorem GlobalTheory.UnipRadNilp.hJ_smul_left (ε : Fin n → Bool) (c : ℂ) (x w : Fin n → ℂ) : hJ ε (c • x) w = star c * hJ ε x w := by sorry
