-- Prove2me | Theorems.hex_7a.hex_8b.Thm_Formalism_L2_Forms_bZ_isUnit
-- name    : Formalism.L2.Forms.bZ_isUnit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:16:42.636082+00:00
-- url     : https://prove2.me/theorems/7a8bd77e-a899-545f-a99b-42326c67ac55
-- title:
--   Forms: b Z is Unit
-- statement:
--   The Forms construction uses the b Z is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrUnit.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrUnit.lean#L94-L96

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
variable {D}

theorem Formalism.L2.Forms.bZ_isUnit {u : D.what₂.Word} (Tf : FormsTied D u) : IsUnit (bZ u Tf.til.z0).det := by sorry
