-- Prove2me | Theorems.hex_78.hex_98.Thm_Formalism_MainNotions_LemmaBAlt_B2_ordContr
-- name    : Formalism.MainNotions.LemmaBAlt.B2.ordContr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:50:00.74273+00:00
-- url     : https://prove2.me/theorems/789838c2-8abd-5cbb-8ca0-8535d8dd3529
-- title:
--   B2: ord Contr
-- statement:
--   The B2 construction uses the ord Contr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L251-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L251-L258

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
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.ordContr {Kj : Finset (Fin (r + K)) → MvPolynomial σ R} {y : Fin (r + K) → MvPolynomial σ R}
    {J : Finset (Fin (r + K))} {b : ℕ}
    (hp : ∀ a, a ∉ Jp J → ∀ e, Ord wv b ((-1) ^ e * y (Fin.castAdd K a) * Kj (insert (Fin.castAdd K a) J)))
    (ht : ∀ a, a ∉ Jt J → ∀ e, Ord wv b ((-1) ^ e * y (Fin.natAdd r a) * Kj (insert (Fin.natAdd r a) J))) :
    Ord wv b (contrR y Kj J) := by sorry
