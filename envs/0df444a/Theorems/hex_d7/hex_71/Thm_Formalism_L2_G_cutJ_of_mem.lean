-- Prove2me | Theorems.hex_d7.hex_71.Thm_Formalism_L2_G_cutJ_of_mem
-- name    : Formalism.L2.G.cutJ_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:00.806824+00:00
-- url     : https://prove2.me/theorems/d771b832-23e0-4622-b44d-9f1900b1eec2
-- title:
--   G: cut J of mem
-- statement:
--   The G construction uses the cut J of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/InstRecFillG.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/InstRecFillG.lean#L19-L22

import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_09.hex_86.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_InstRecFillG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G Formalism.MainNotions.Inhab
variable {D : D7}

theorem Formalism.L2.G.cutJ_of_mem {j : ℕ} (hj : j ∈ SizeData₂.lifts D) : cutJ D j = j := by sorry
