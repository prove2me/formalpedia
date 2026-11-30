-- Prove2me | Theorems.hex_52.hex_8e.Thm_Formalism_MainNotions_SumRepresentations_rootMult_le_of_maps
-- name    : Formalism.MainNotions.SumRepresentations.rootMult_le_of_maps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:02:06.17648+00:00
-- url     : https://prove2.me/theorems/528e50c1-3bbf-54bd-8797-2cff00cb139c
-- title:
--   Sum Representations: root Mult le of maps
-- statement:
--   The Sum Representations construction uses the root Mult le of maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1229-L1237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1229-L1237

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
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (G H.E N.Om →* GL (Fin R.nV) (N.O i)))

theorem Formalism.MainNotions.SumRepresentations.rootMult_le_of_maps {O K k : Type} [CommRing O] [Field K] [Field k] (f : O →+* K)
    (hf : Function.Injective f) (g : O →+* k) (F : O[X]) (hF : F.Monic) (c : O) :
    (F.map f).rootMultiplicity (f c) ≤ (F.map g).rootMultiplicity (g c) := by sorry
