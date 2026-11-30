-- Prove2me | Theorems.hex_90.hex_ce.Thm_GlobalTheory_bijective_algebraMap_of_subsingleton_algHom
-- name    : GlobalTheory.bijective_algebraMap_of_subsingleton_algHom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T15:08:02.753192+00:00
-- url     : https://prove2.me/theorems/90ce5874-5aed-47e0-8083-0031ee1a3fb1
-- title:
--   Global Theory: bijective algebra Map of subsingleton alg Hom
-- statement:
--   The Global Theory construction uses the bijective algebra Map of subsingleton alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints.lean#L36-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints.lean#L36-L102

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
local notation "OO" p:max => (Valuation.valuationSubring (Valued.v : Valuation (PadicAlgCl p) NNReal))
local notation "cPt" p:max => (IsLocalRing.closedPoint (OO p) : Sp (OO p))
local notation "gPt" p:max => spMap (ValuationSubring.subtype (OO p))
open GlobalTheory

theorem GlobalTheory.bijective_algebraMap_of_subsingleton_algHom {R A : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CharZero R] [CommRing A] [IsReduced A] [Nontrivial A] [Algebra R A]
    [Algebra.IsIntegral R A]
    (hgen : ∀ P : Ideal A, P.IsPrime → ∃ Q : Ideal A, Q.IsPrime ∧ Q ≤ P ∧
      Q.comap (algebraMap R A) = ⊥)
    (huniq : ∀ σ τ : A →ₐ[R] AlgebraicClosure (FractionRing R), σ = τ) :
    Function.Bijective (algebraMap R A) := by sorry
