-- Prove2me | Theorems.hex_70.hex_e4.Thm_Formalism_L2_Col_gll_N
-- name    : Formalism.L2.Col.gll_N
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:46:08.2543+00:00
-- url     : https://prove2.me/theorems/70e4f560-5eef-5d2d-94c0-984e8c56ddfa
-- title:
--   Col: gll N
-- statement:
--   The Col construction uses the gll N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlLev.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlLev.lean#L14-L14

import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_fd.hex_55.Def_Formalism_LocalToGlobal_Columns_TiedGlLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions (Ranks)
open Formalism.L2.Forms (InJ aOf skipOf fcOf)

theorem Formalism.L2.Col.gll_N (R : Ranks) (j : ℕ) : R.N j = R.k + j + j * R.t := by sorry
