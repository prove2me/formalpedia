-- Prove2me | Theorems.hex_6a.hex_08.Thm_Formalism_MainNotions_SumRepresentations_isSSRep_of_finite
-- name    : Formalism.MainNotions.SumRepresentations.isSSRep_of_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:10:45.896343+00:00
-- url     : https://prove2.me/theorems/6a082e1c-38c1-4321-bd92-3b5bd375256b
-- title:
--   Sum Representations: is SSRep of finite
-- statement:
--   The Sum Representations construction uses the is SSRep of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1294-L1310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1294-L1310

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
variable {Γ : Type} [Group Γ] {k : Type} [Field k] {a : ℕ}

theorem Formalism.MainNotions.SumRepresentations.isSSRep_of_finite [CharZero k] (ρ : Γ →* GL (Fin a) k) (hfin : (Set.range ρ).Finite) :
    IsSSRep ρ := by sorry
