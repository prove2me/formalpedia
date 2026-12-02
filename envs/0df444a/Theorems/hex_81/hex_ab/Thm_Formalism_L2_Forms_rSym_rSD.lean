-- Prove2me | Theorems.hex_81.hex_ab.Thm_Formalism_L2_Forms_rSym_rSD
-- name    : Formalism.L2.Forms.rSym_rSD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:18:54.349422+00:00
-- url     : https://prove2.me/theorems/81ab3bee-ca82-5588-b68a-a4cc5930b091
-- title:
--   Forms: r Sym r SD
-- statement:
--   The Forms construction uses the r Sym r SD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedSym.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedSym.lean#L14-L18

import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_60.hex_46.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwLv
import Definitions.hex_47.hex_9d.Def_Formalism_LocalToGlobal_HermitianForms_DefsGH
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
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
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct

theorem Formalism.L2.Forms.rSym_rSD (R : Ranks) : rSym R.k (rSD R) = R.r := by sorry
