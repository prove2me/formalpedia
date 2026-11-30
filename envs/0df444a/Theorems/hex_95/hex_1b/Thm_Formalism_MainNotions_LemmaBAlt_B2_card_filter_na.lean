-- Prove2me | Theorems.hex_95.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_B2_card_filter_na
-- name    : Formalism.MainNotions.LemmaBAlt.B2.card_filter_na
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:09:08.726661+00:00
-- url     : https://prove2.me/theorems/951bcb22-9b0e-4ae9-b6f1-90a1dd8ed162
-- title:
--   B2: card filter na
-- statement:
--   The B2 construction uses the card filter na property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L68-L75

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable {r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.card_filter_na (J : Finset (Fin (r + K))) (b : Fin K) :
    (J.filter fun j => Fin.natAdd r b < j).card = ((Jt J).filter fun b' => b < b').card := by sorry
