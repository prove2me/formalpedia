-- Prove2me | Theorems.hex_8d.hex_2c.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_inv_last
-- name    : Formalism.L2.SG.RealObj.InfCut.PtRepPf.inv_last
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:53:19.564921+00:00
-- url     : https://prove2.me/theorems/8d2c2c71-0e6d-5c57-adb7-2987ee9c9fe7
-- title:
--   Pt Rep Pf: inv last
-- statement:
--   The Pt Rep Pf construction uses the inv last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean#L408-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean#L408-L410

import Mathlib
import Definitions.hex_7b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfA
import Definitions.hex_f1.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfB
import Theorems.hex_16.hex_0f.Thm_Formalism_FourierDecayAlt_P_A5x2_inv_last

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

theorem Formalism.L2.SG.RealObj.InfCut.PtRepPf.inv_last {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    Z⁻¹ (Fin.last r) (Fin.last r) = (Z.det)⁻¹ * Dl Z r := by sorry
