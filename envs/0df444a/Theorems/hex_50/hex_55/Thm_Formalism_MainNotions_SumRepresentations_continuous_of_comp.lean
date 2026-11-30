-- Prove2me | Theorems.hex_50.hex_55.Thm_Formalism_MainNotions_SumRepresentations_continuous_of_comp
-- name    : Formalism.MainNotions.SumRepresentations.continuous_of_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:48:31.643878+00:00
-- url     : https://prove2.me/theorems/50554bdd-6416-50b0-aa2e-8f7e24748a21
-- title:
--   Sum Representations: continuous of comp
-- statement:
--   The Sum Representations construction uses the continuous of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L324-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L324-L341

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

theorem Formalism.MainNotions.SumRepresentations.continuous_of_comp {O : Type} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] {J : Ideal O}
    (hJ : IsAdic J) {L : Type} [NormedField L] (ι : O →+* L)
    (hε : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ x, ‖ι x‖ < ε → x ∈ J ^ n)
    {X : Type} [TopologicalSpace X] (f : X → O) (hf : Continuous (fun x => ι (f x))) : Continuous f := by sorry
