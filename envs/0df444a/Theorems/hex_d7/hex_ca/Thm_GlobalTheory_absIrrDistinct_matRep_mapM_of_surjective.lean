-- Prove2me | Theorems.hex_d7.hex_ca.Thm_GlobalTheory_absIrrDistinct_matRep_mapM_of_surjective
-- name    : GlobalTheory.absIrrDistinct_matRep_mapM_of_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:13:47.080875+00:00
-- url     : https://prove2.me/theorems/d7cafb6c-860d-52ca-a57f-9ba61f22fc51
-- title:
--   Global Theory: abs Irr Distinct mat Rep map M of surjective
-- statement:
--   The Global Theory construction uses the abs Irr Distinct mat Rep map M of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AbsIrrDistinctMapSurjective.lean#L52-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AbsIrrDistinctMapSurjective.lean#L52-L67

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_09.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AbsIrrDistinctMapSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory

theorem GlobalTheory.absIrrDistinct_matRep_mapM_of_surjective : ∀ {k Γ : Type} [Field k] [Group Γ] {L : Type} [Field L] (f : k →+* L), Function.Surjective f → ∀ {a : ℕ} (M : Γ →* Matrix (Fin a) (Fin a) k), AbsIrrDistinct (matRep M) → AbsIrrDistinct (matRep (mapM f M)) := by sorry
