-- Prove2me | Theorems.hex_a2.hex_80.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_gv_facts
-- name    : Formalism.L2.SG.RealObj.InfCut.PtRepPf.gv_facts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:45:29.769154+00:00
-- url     : https://prove2.me/theorems/a2806158-22c9-533e-a4e9-9f715da72854
-- title:
--   Pt Rep Pf: gv facts
-- statement:
--   The Pt Rep Pf construction uses the gv facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean#L412-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean#L412-L425

import Mathlib
import Definitions.hex_7b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfA
import Definitions.hex_f1.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfB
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
variable {m : ℕ}

theorem Formalism.L2.SG.RealObj.InfCut.PtRepPf.gv_facts {r : ℕ} {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hG : 0 < Gv T T' Z) : IsUnit Z.det ∧ T * T' * ‖Z⁻¹ (Fin.last r) (Fin.last r)‖ ^ 2 < 1 := by sorry
