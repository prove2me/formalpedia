-- Prove2me | Theorems.hex_ca.hex_06.Thm_GlobalTheory_NoethLiftObj_bc_facts
-- name    : GlobalTheory.NoethLiftObj.bc_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:05:19.612167+00:00
-- url     : https://prove2.me/theorems/ca06865a-2500-50ac-839f-9afca27b9b48
-- title:
--   Noeth Lift Obj: bc facts
-- statement:
--   The Noeth Lift Obj construction uses the bc facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrothendieckMessingLiftOfNoetherianCase.lean#L200-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrothendieckMessingLiftOfNoetherianCase.lean#L200-L213

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsToFinitelyGeneratedSubringStatement
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_1d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftOfNoetherianCase
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull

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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published
  GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.NoethLiftObj

theorem GlobalTheory.NoethLiftObj.bc_facts (P : AbelianDeRham) {S R : Type} [CommRing S] [CommRing R] {σ : S →+* R} {g : ℕ}
    {B : Over (Sp S)} [GrpObj B] {A : Over (Sp R)} [GrpObj A] {φ : A.left ⟶ B.left}
    (h : IsGrpPullback A B (spMap σ) φ) (hB : IsAbelianScheme B) (hg : SmoothOfRelativeDimension g B.hom) :
    Submodule.span R (Set.range (redMor h).pull) = ⊤ ∧
      (∀ x : HdR B, ∃ x' : HdR A, ∀ c, x' ((redMor h).pull c) = σ (x c)) ∧
      PrimitiveSubmodule A = Submodule.span R ((redMor h).pull '' (PrimitiveSubmodule B)) := by sorry
