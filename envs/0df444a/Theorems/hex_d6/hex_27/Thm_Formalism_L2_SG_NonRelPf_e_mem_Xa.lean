-- Prove2me | Theorems.hex_d6.hex_27.Thm_Formalism_L2_SG_NonRelPf_e_mem_Xa
-- name    : Formalism.L2.SG.NonRelPf.e_mem_Xa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:04:19.171431+00:00
-- url     : https://prove2.me/theorems/d6270b2d-cd3f-41e0-bb02-6623fa6d1527
-- title:
--   Non Rel Pf: e mem Xa
-- statement:
--   The Non Rel Pf construction uses the e mem Xa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/LiePowRPerp.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/LiePowRPerp.lean#L40-L40

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_87.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NonRelPf
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
attribute [local instance] qMod
variable (F : FlagG S r T)

theorem Formalism.L2.SG.NonRelPf.e_mem_Xa (a : Fin r) : F.e a ∈ F.Xa (a.1 + 1) := by sorry
