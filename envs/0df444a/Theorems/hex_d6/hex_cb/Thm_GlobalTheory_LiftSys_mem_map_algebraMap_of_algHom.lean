-- Prove2me | Theorems.hex_d6.hex_cb.Thm_GlobalTheory_LiftSys_mem_map_algebraMap_of_algHom
-- name    : GlobalTheory.LiftSys.mem_map_algebraMap_of_algHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T13:30:22.105072+00:00
-- url     : https://prove2.me/theorems/d6cbb1f5-6115-5d8b-804b-d7e8385d5c7d
-- title:
--   Lift Sys: mem map algebra Map of alg Hom
-- statement:
--   The Lift Sys construction uses the mem map algebra Map of alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareZeroLiftSystemFiltrationInfEqAndFull.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareZeroLiftSystemFiltrationInfEqAndFull.lean#L18-L22

import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_7f.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealCochainOfCoboundaryConstantsStatement
import Definitions.hex_3a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLocIsoSquareZeroSmoothLiftSystemsStatement
import Definitions.hex_37.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocIsoTransportCochainsInIdealStatement
import Definitions.hex_57.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroLiftSystemFiltrationInfEqAndFull
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.LiftSys GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftSys

theorem GlobalTheory.LiftSys.mem_map_algebraMap_of_algHom {R : Type} [CommRing R] {I : Ideal R} {A B : Type} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A →ₐ[R] B) {x : A} (hx : x ∈ I.map (algebraMap R A)) :
    e x ∈ I.map (algebraMap R B) := by sorry
