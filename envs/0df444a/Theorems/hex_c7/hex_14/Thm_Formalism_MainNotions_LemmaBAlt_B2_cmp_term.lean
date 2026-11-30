-- Prove2me | Theorems.hex_c7.hex_14.Thm_Formalism_MainNotions_LemmaBAlt_B2_cmp_term
-- name    : Formalism.MainNotions.LemmaBAlt.B2.cmp_term
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:43:08.446914+00:00
-- url     : https://prove2.me/theorems/c714f53a-811d-4857-a52b-83f3c9097a40
-- title:
--   B2: cmp term
-- statement:
--   The B2 construction uses the cmp term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L160-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L160-L167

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

theorem Formalism.MainNotions.LemmaBAlt.B2.cmp_term {a e : ℕ} (o : ℕ) {y : MvPolynomial σ R} (f : MvPolynomial σ R) (hy : IsW wv y a) :
    weightedHomogeneousComponent wv (a + o) ((-1) ^ e * y * f) =
      (-1) ^ e * y * weightedHomogeneousComponent wv o f := by sorry
