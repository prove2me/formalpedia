-- Prove2me | Theorems.hex_c4.hex_eb.Thm_Formalism_L2_FormalSeriesBounds_first_vanishing_core
-- name    : Formalism.L2.FormalSeriesBounds.first_vanishing_core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:30:23.399128+00:00
-- url     : https://prove2.me/theorems/c4eb9042-70b3-55d5-961c-af9bd6f5d6e4
-- title:
--   Formal Series Bounds: first vanishing core
-- statement:
--   The Formal Series Bounds construction uses the first vanishing core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/FirstVanishingCore.lean#L121-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/FirstVanishingCore.lean#L121-L127

import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_3f.hex_0d.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds

theorem Formalism.L2.FormalSeriesBounds.first_vanishing_core : FirstVanishingCore := by sorry
