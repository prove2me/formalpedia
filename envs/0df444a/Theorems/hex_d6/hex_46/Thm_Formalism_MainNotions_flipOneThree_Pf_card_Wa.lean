-- Prove2me | Theorems.hex_d6.hex_46.Thm_Formalism_MainNotions_flipOneThree_Pf_card_Wa
-- name    : Formalism.MainNotions.flipOneThree.Pf.card_Wa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:58:36.653342+00:00
-- url     : https://prove2.me/theorems/d6464b5a-74a0-55cc-9e1d-9807dce48d93
-- title:
--   Pf: card Wa
-- statement:
--   The Pf construction uses the card Wa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/DensityNumericalFacts.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/DensityNumericalFacts.lean#L41-L42

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames

theorem Formalism.MainNotions.flipOneThree.Pf.card_Wa (X : Dat) (τ : ℕ) : (X.Wa τ).card = (X.Wa 0).card := by sorry
