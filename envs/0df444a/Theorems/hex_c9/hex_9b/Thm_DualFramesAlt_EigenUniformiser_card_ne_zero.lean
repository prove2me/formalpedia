-- Prove2me | Theorems.hex_c9.hex_9b.Thm_DualFramesAlt_EigenUniformiser_card_ne_zero
-- name    : DualFramesAlt.EigenUniformiser.card_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:19:41.508962+00:00
-- url     : https://prove2.me/theorems/c99bfda5-e034-482b-9f01-eac402fa19ca
-- title:
--   Eigen Uniformiser: card ne zero
-- statement:
--   The Eigen Uniformiser construction uses the card ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L40-L40

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] {Δ : Type*} [Group Δ] [Fintype Δ] [IsCyclic Δ]
variable (D : Data O Δ)

theorem DualFramesAlt.EigenUniformiser.card_ne_zero : Fintype.card Δ ≠ 0 := by sorry
