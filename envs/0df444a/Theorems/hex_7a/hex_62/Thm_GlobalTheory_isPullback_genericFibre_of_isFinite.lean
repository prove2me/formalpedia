-- Prove2me | Theorems.hex_7a.hex_62.Thm_GlobalTheory_isPullback_genericFibre_of_isFinite
-- name    : GlobalTheory.isPullback_genericFibre_of_isFinite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:35:33.050241+00:00
-- url     : https://prove2.me/theorems/7a622c52-5399-5f16-b4d2-3ebb9f6d34e8
-- title:
--   Global Theory: is Pullback generic Fibre of is Finite
-- statement:
--   The Global Theory construction uses the is Pullback generic Fibre of is Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ModelFiniteOverModuliModelDescends.lean#L56-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ModelFiniteOverModuliModelDescends.lean#L56-L147

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLiftOfDensePart
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_22.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModelFiniteOverModuliModelDescends
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory

theorem GlobalTheory.isPullback_genericFibre_of_isFinite {O₀ O K F : Type} [CommRing O₀] [CommRing O] [Field K]
    [Field F] (β₀ : O₀ →+* K) (β : O →+* F) (b : O₀ →+* O) (i : K →+* F)
    (h₀ : @IsFractionRing O₀ _ K _ β₀.toAlgebra) (h : @IsFractionRing O _ F _ β.toAlgebra)
    (hb : β.comp b = i.comp β₀) [Smooth (spMap i)]
    {X Y U : Scheme.{0}} [GlobalTheory.IsNormalScheme X] [GlobalTheory.IsNormalScheme Y]
    (sX : X ⟶ Sp O₀) [LocallyOfFiniteType sX] (sY : Y ⟶ Sp O) (sU : U ⟶ Sp K)
    (π : Y ⟶ X) (w : π ≫ sX = sY ≫ spMap b) [IsFinite (pullback.lift π sY w)]
    (jX : U ⟶ pullback sX (spMap β₀)) [IsOpenImmersion jX] [IsDominant jX]
    (hjX : jX ≫ pullback.snd _ _ = sU)
    (jY : pullback sU (spMap i) ⟶ pullback sY (spMap β)) [IsDominant jY]
    (hjY : jY ≫ pullback.snd _ _ = pullback.snd _ _)
    (e : pullback sY (spMap β) ⟶ pullback sX (spMap β₀))
    (he₁ : e ≫ pullback.fst _ _ = pullback.fst _ _ ≫ π)
    (he₂ : e ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap i)
    (hj : jY ≫ e = pullback.fst _ _ ≫ jX) :
    IsPullback e (pullback.snd _ _) (pullback.snd sX (spMap β₀)) (spMap i) := by sorry
