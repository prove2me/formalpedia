-- Prove2me | Theorems.hex_d6.hex_e7.Thm_Formalism_L2_Forms_Forms0_dn
-- name    : Formalism.L2.Forms.Forms0.dn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:58:02.181035+00:00
-- url     : https://prove2.me/theorems/d6e79d80-fe4f-58fa-b6da-30a71a65087e
-- title:
--   Forms0: dn
-- statement:
--   The Forms0 construction uses the dn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/CharacterFiniteLevelZeroOfForms.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/CharacterFiniteLevelZeroOfForms.lean#L19-L23

import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions

theorem Formalism.L2.Forms.Forms0.dn {D : D7} {u : D.what₂.Word} (T : Forms0 D u) (i : ℕ) (hi : i ≤ D.R.m) (h : i = 0) :
    DnTie (T.lv i hi h) (T.cls i hi h) (T.val i hi h) := by sorry
