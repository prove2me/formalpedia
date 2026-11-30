-- Prove2me | Theorems.hex_a3.hex_73.Thm_Formalism_MainNotions_flipOneThree_Pf_ta_isHom_prodX
-- name    : Formalism.MainNotions.flipOneThree.Pf.ta_isHom_prodX
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:08:20.388342+00:00
-- url     : https://prove2.me/theorems/a37376b6-acf0-5552-834d-693302cb157a
-- title:
--   Pf: ta is Hom prod X
-- statement:
--   The Pf construction uses the ta is Hom prod X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ExplicitMapOntoTwoLetterSpace.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ExplicitMapOntoTwoLetterSpace.lean#L76-L78

import Definitions.hex_bc.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TieDefs
import Definitions.hex_47.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ExplicitMapOntoTwoLetterSpace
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.CountingSumsFrames.Har4 Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.ta_isHom_prodX {A : Type} [CommRing A] {k : ℕ} (a : Fin k → ℕ) :
    (∏ i, X i ^ a i : MvPolynomial (Fin k) A).IsHomogeneous (∑ i, a i) := by sorry
