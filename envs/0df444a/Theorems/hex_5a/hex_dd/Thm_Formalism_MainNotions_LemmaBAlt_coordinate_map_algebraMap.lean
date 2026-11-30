-- Prove2me | Theorems.hex_5a.hex_dd.Thm_Formalism_MainNotions_LemmaBAlt_coordinate_map_algebraMap
-- name    : Formalism.MainNotions.LemmaBAlt.coordinate_map_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:47:07.72294+00:00
-- url     : https://prove2.me/theorems/5addf4da-86ab-412b-ac37-745a12ff391d
-- title:
--   Lemma BAlt: coordinate map algebra Map
-- statement:
--   The Lemma BAlt construction uses the coordinate map algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L81-L83

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (n : ℕ)

theorem Formalism.MainNotions.LemmaBAlt.coordinate_map_algebraMap (x : MvPolynomial (Fin n × Fin n) R) :
    coordinateMap φ n (algebraMap _ _ x) = algebraMap _ _ (MvPolynomial.map φ x) := by sorry
