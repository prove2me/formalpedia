-- Prove2me | Theorems.hex_8b.hex_c2.Thm_Formalism_MainNotions_SumRepresentations_isHeckeGalois_of_conj
-- name    : Formalism.MainNotions.SumRepresentations.isHeckeGalois_of_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:23:23.496881+00:00
-- url     : https://prove2.me/theorems/8bc26f60-74ab-407d-aca9-58322181686d
-- title:
--   Sum Representations: is Hecke Galois of conj
-- statement:
--   The Sum Representations construction uses the is Hecke Galois of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L408-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L408-L436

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
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem Formalism.MainNotions.SumRepresentations.isHeckeGalois_of_conj (i : N.Loc) (x : N.X i) (ρ : G H.E N.Om →* GL (Fin R.nV) (Qbar (N.l i)))
    (hρ : At.IsHeckeGaloisQ N A i x ρ) (r : G H.E N.Om →* GL (Fin R.nV) (N.O i))
    (Pm : GL (Fin R.nV) (Qbar (N.l i))) (h : ∀ g, mapRep (iotaOQ N A i) r g = Pm⁻¹ * ρ g * Pm) :
    IsHeckeGalois N i x r := by sorry
