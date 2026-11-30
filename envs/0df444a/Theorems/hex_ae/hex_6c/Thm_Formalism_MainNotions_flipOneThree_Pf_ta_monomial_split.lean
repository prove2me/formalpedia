-- Prove2me | Theorems.hex_ae.hex_6c.Thm_Formalism_MainNotions_flipOneThree_Pf_ta_monomial_split
-- name    : Formalism.MainNotions.flipOneThree.Pf.ta_monomial_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:08:53.820739+00:00
-- url     : https://prove2.me/theorems/ae6c77f0-2bad-5325-af5b-c0df8a3873fd
-- title:
--   Pf: ta monomial split
-- statement:
--   The Pf construction uses the ta monomial split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ExplicitMapOntoTwoLetterSpace.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ExplicitMapOntoTwoLetterSpace.lean#L80-L85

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

theorem Formalism.MainNotions.flipOneThree.Pf.ta_monomial_split {K : Type} [Field K] {k : ℕ} (v : XY k →₀ ℕ) (c : K) :
    (monomial v c : PolXY K k) = c • (rename Sum.inl (∏ i : Fin k, X i ^ v (Sum.inl i)) *
      rename Sum.inr (∏ i : Fin k, X i ^ v (Sum.inr i))) := by sorry
