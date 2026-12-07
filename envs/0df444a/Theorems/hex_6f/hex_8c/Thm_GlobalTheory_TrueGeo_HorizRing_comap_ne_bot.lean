-- Prove2me | Theorems.hex_6f.hex_8c.Thm_GlobalTheory_TrueGeo_HorizRing_comap_ne_bot
-- name    : GlobalTheory.TrueGeo.HorizRing.comap_ne_bot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:45:39.057503+00:00
-- url     : https://prove2.me/theorems/6f8cceab-2b55-50df-819e-518248c6984e
-- title:
--   Horiz Ring: comap ne bot
-- statement:
--   The Horiz Ring construction uses the comap ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsExtPlaceOfNeZeroMaximal.lean#L39-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsExtPlaceOfNeZeroMaximal.lean#L39-L50

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_1c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHorizontalPrimeLeOfIsMaximal
import Definitions.hex_b3.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRatA
import Definitions.hex_a8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtPlaceOfNeZeroMaximal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open Pointwise
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.HorizRing
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TrueGeo.HorizRing.comap_ne_bot {R : Type} [CommRing R] [Algebra (𝓞 F) R] [Algebra.FiniteType (𝓞 F) R] (𝔪 : Ideal R)
    [h : 𝔪.IsMaximal] : 𝔪.comap (algebraMap (𝓞 F) R) ≠ ⊥ := by sorry
