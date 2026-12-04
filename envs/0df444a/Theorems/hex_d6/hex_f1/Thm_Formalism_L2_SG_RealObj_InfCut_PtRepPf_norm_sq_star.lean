-- Prove2me | Theorems.hex_d6.hex_f1.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_norm_sq_star
-- name    : Formalism.L2.SG.RealObj.InfCut.PtRepPf.norm_sq_star
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:16:40.271268+00:00
-- url     : https://prove2.me/theorems/d6f142a5-6142-558a-8710-15f1dc3fb17f
-- title:
--   Pt Rep Pf: norm sq star
-- statement:
--   The Pt Rep Pf construction uses the norm sq star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfD.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfD.lean#L15-L16

import Mathlib
import Definitions.hex_8a.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfC
import Definitions.hex_42.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.PtRepPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ}

theorem Formalism.L2.SG.RealObj.InfCut.PtRepPf.norm_sq_star (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by sorry
