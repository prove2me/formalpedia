-- Prove2me | Theorems.hex_94.hex_41.Thm_GlobalTheory_FamRep_exists_glue
-- name    : GlobalTheory.FamRep.exists_glue
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T07:46:30.247846+00:00
-- url     : https://prove2.me/theorems/9441b2b3-5af8-5c4b-9901-861bb147d805
-- title:
--   Fam Rep: exists glue
-- statement:
--   The Fam Rep construction uses the exists glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsGrpPullbackOfLoc.lean#L25-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsGrpPullbackOfLoc.lean#L25-L44

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_0b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SurjectiveAppTopPullbackSndOfApp
import Definitions.hex_03.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AppTopSurjective
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_71.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsGrpPullbackOfLoc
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
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.FamRep

theorem GlobalTheory.FamRep.exists_glue {X Y : Scheme.{0}} {I : Type} (U : I → Scheme.{0}) (j : ∀ i, U i ⟶ X) (g : ∀ i, U i ⟶ Y)
    (hj : ∀ i, IsOpenImmersion (j i)) (hc : ∀ p : X, ∃ i, p ∈ Set.range (j i))
    (h : ∀ i i' (y : U i), j i y ∈ Set.range (j i') → ∃ (W : Scheme.{0}) (a : W ⟶ U i) (a' : W ⟶ U i'),
      IsOpenImmersion a ∧ y ∈ Set.range a ∧ a ≫ j i = a' ≫ j i' ∧ a ≫ g i = a' ≫ g i') :
    ∃ G : X ⟶ Y, ∀ i, j i ≫ G = g i := by sorry
