-- Prove2me | Theorems.hex_ba.hex_2b.Thm_Formalism_MainNotions_SumRepresentations_isSSRep_conj
-- name    : Formalism.MainNotions.SumRepresentations.isSSRep_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:13:20.255048+00:00
-- url     : https://prove2.me/theorems/ba2b06d9-62d3-4a53-abae-3319de052299
-- title:
--   Sum Representations: is SSRep conj
-- statement:
--   The Sum Representations construction uses the is SSRep conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L193-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L193-L222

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
variable {Γ : Type} [Group Γ] {a : ℕ}

theorem Formalism.MainNotions.SumRepresentations.isSSRep_conj {k : Type} [Field k] (ρ ρ' : Γ →* GL (Fin a) k) (Pm : GL (Fin a) k)
    (h : ∀ g, ρ' g = Pm⁻¹ * ρ g * Pm) (hs : IsSSRep ρ) : IsSSRep ρ' := by sorry
