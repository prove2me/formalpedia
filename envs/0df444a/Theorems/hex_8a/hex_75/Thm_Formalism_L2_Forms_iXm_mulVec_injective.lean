-- Prove2me | Theorems.hex_8a.hex_75.Thm_Formalism_L2_Forms_iXm_mulVec_injective
-- name    : Formalism.L2.Forms.iXm_mulVec_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:16:38.486707+00:00
-- url     : https://prove2.me/theorems/8a75729b-1a02-5e04-830b-66de39fb2426
-- title:
--   Forms: i Xm mul Vec injective
-- statement:
--   The Forms construction uses the i Xm mul Vec injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrUnit.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrUnit.lean#L62-L65

import Definitions.hex_6f.hex_88.Def_Formalism_LocalToGlobal_HermitianForms_TiedBr
import Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Matrix
variable (D : D7)

theorem Formalism.L2.Forms.iXm_mulVec_injective : Function.Injective (iXm D).mulVec := by sorry
