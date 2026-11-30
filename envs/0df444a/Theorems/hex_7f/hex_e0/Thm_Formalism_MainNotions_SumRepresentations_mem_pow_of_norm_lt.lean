-- Prove2me | Theorems.hex_7f.hex_e0.Thm_Formalism_MainNotions_SumRepresentations_mem_pow_of_norm_lt
-- name    : Formalism.MainNotions.SumRepresentations.mem_pow_of_norm_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:33:18.473161+00:00
-- url     : https://prove2.me/theorems/7fe01edd-5c51-5894-b0d1-1e0b4b0377f3
-- title:
--   Sum Representations: mem pow of norm lt
-- statement:
--   The Sum Representations construction uses the mem pow of norm lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L361-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L361-L390

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.SumRepresentations.mem_pow_of_norm_lt {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] {L : Type} [NormedField L]
    (ι : O →+* L) (hinj : Function.Injective ι) (hz : ∀ z : ℤ_[l], ‖ι (algebraMap ℤ_[l] O z)‖ ≤ 1) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ‖ι x‖ < ε → x ∈ IsLocalRing.maximalIdeal O ^ n := by sorry
