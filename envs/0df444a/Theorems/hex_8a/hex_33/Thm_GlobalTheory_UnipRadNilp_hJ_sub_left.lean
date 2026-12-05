-- Prove2me | Theorems.hex_8a.hex_33.Thm_GlobalTheory_UnipRadNilp_hJ_sub_left
-- name    : GlobalTheory.UnipRadNilp.hJ_sub_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:33.334553+00:00
-- url     : https://prove2.me/theorems/8a33c945-831c-52d8-bf17-9680423ea45d
-- title:
--   Unip Rad Nilp: h J sub left
-- statement:
--   The Unip Rad Nilp construction uses the h J sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPlaceFlagUnipotentRadicalIsUnipotent.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPlaceFlagUnipotentRadicalIsUnipotent.lean#L16-L17

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NGClosed
import Definitions.hex_6b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFlagUnipotentRadicalIsUnipotent
import Theorems.hex_50.hex_52.Thm_Formalism_L2_SG_PoincareInHH_Cut_hJ_sub_left
import Theorems.hex_b0.hex_af.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_sub_left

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

theorem GlobalTheory.UnipRadNilp.hJ_sub_left (ε : Fin n → Bool) (x y w : Fin n → ℂ) : hJ ε (x - y) w = hJ ε x w - hJ ε y w := by sorry
