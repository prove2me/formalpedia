-- Prove2me | Theorems.hex_8a.hex_c2.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_fam_w
-- name    : Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr.fam_w
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:47:04.558214+00:00
-- url     : https://prove2.me/theorems/8ac264fa-7228-51e6-9b9b-43b75476a542
-- title:
--   Fr: fam w
-- statement:
--   The Fr construction uses the fam w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean#L182-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean#L182-L183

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
variable {n : ℕ} (ε : Fin n → Bool)
variable {ε}
open Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr
variable {r k : ℕ} (F : Fr ε r k)

theorem Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr.fam_w (a : Fin (r + 1)) (i : Fin k) : hJ ε (fam F.e F.z a) (F.wb i) = 0 := by sorry
