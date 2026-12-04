-- Prove2me | Theorems.hex_54.hex_68.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_dot_vmv
-- name    : Formalism.L2.SG.RealObj.InfCut.PtRepPf.dot_vmv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:53:08.314957+00:00
-- url     : https://prove2.me/theorems/54687269-ad59-535e-b1fa-bc09ca217204
-- title:
--   Pt Rep Pf: dot vmv
-- statement:
--   The Pt Rep Pf construction uses the dot vmv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean#L327-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean#L327-L332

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

theorem Formalism.L2.SG.RealObj.InfCut.PtRepPf.dot_vmv (x a b y : Fin m → ℂ) : star x ⬝ᵥ (vecMulVec a b *ᵥ y) = (star x ⬝ᵥ a) * (b ⬝ᵥ y) := by sorry
