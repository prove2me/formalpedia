-- Prove2me | Theorems.hex_d6.hex_83.Thm_Formalism_L2_SG_LemmaN_lemmaNc
-- name    : Formalism.L2.SG.LemmaN.lemmaNc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:47:18.360423+00:00
-- url     : https://prove2.me/theorems/d683ec8c-0cfd-5788-9952-ba06e65d25fa
-- title:
--   Lemma N: lemma Nc
-- statement:
--   The Lemma N construction uses the lemma Nc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/LemmaN.lean#L89-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/LemmaN.lean#L89-L99

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_e2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_LemmaN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LemmaN
open NumberField IsDedekindDomain Ideal

theorem Formalism.L2.SG.LemmaN.lemmaNc : LemmaNc := by sorry
