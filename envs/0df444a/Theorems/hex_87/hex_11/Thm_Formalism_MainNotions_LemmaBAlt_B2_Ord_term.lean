-- Prove2me | Theorems.hex_87.hex_11.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_term
-- name    : Formalism.MainNotions.LemmaBAlt.B2.Ord.term
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:51:53.324151+00:00
-- url     : https://prove2.me/theorems/8711332c-ad7b-50e0-a42f-f5459f69952c
-- title:
--   Ord: term
-- statement:
--   The Ord construction uses the term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L130-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L130-L136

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
variable {σ : Type*} {R : Type*} [CommRing R] (wv : σ → ℕ)
variable {wv}

theorem Formalism.MainNotions.LemmaBAlt.B2.Ord.term {a b b' e : ℕ} {y f : MvPolynomial σ R} (hy : IsW wv y a) (h : Ord wv b f) (hb : b' ≤ a + b) :
    Ord wv b' ((-1) ^ e * y * f) := by sorry
