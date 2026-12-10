-- Prove2me | Theorems.hex_6a.hex_3b.Thm_GlobalTheory_LBObs_mul_eq_zero_of_mem_map
-- name    : GlobalTheory.LBObs.mul_eq_zero_of_mem_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T08:48:23.979729+00:00
-- url     : https://prove2.me/theorems/6a3b7acd-3b4e-551d-97a7-d69b403e8b3c
-- title:
--   LBObs: mul eq zero of mem map
-- statement:
--   The LBObs construction uses the mul eq zero of mem map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitCocycleLiftObstructionUnique.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitCocycleLiftObstructionUnique.lean#L15-L19

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentationSigmaMapBasicProperties
import Definitions.hex_bb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentationSigmaMapNatural
import Definitions.hex_4e.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentationSigmaMapInjectiveOfFlat
import Definitions.hex_16.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitCocycleLiftObstructionUnique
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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.LBObs

theorem GlobalTheory.LBObs.mul_eq_zero_of_mem_map {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {I : Ideal R} (hI : I ^ 2 = 0)
    {x x' : B} (hx : x ∈ I.map (algebraMap R B)) (hx' : x' ∈ I.map (algebraMap R B)) : x * x' = 0 := by sorry
