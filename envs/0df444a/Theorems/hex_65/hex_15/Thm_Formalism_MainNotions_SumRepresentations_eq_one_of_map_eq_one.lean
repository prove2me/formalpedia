-- Prove2me | Theorems.hex_65.hex_15.Thm_Formalism_MainNotions_SumRepresentations_eq_one_of_map_eq_one
-- name    : Formalism.MainNotions.SumRepresentations.eq_one_of_map_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:35:00.250226+00:00
-- url     : https://prove2.me/theorems/6515153a-a59b-52d6-981c-7685627cff7f
-- title:
--   Sum Representations: eq one of map eq one
-- statement:
--   The Sum Representations construction uses the eq one of map eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L610-L617
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L610-L617

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology

theorem Formalism.MainNotions.SumRepresentations.eq_one_of_map_eq_one {A B : Type} [CommRing A] [IsDomain A] [CommRing B] (f : A →+* B) (n : ℕ)
    (hn : ((n : ℕ) : B) ≠ 0) (x : A) (hx : x ^ n = 1) (hf : f x = 1) : x = 1 := by sorry
