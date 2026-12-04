-- Prove2me | Theorems.hex_87.hex_1f.Thm_GlobalTheory_AbelianPDiv_finrank_eq_of_field
-- name    : GlobalTheory.AbelianPDiv.finrank_eq_of_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:29:11.693801+00:00
-- url     : https://prove2.me/theorems/871f164f-e417-50b8-91d9-e0997ca8b84c
-- title:
--   Abelian PDiv: finrank eq of field
-- statement:
--   The Abelian PDiv construction uses the finrank eq of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullbackBaseChange.lean#L130-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullbackBaseChange.lean#L130-L151

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_dd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NatCardAlgHomEqFinrankOfIsReducedOfIsFractionRin
import Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct Coalgebra Bialgebra WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme mulN)
open GlobalTheory.DeRham (spOver spOver_comp)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbelianPDiv
open PDiv
variable {O : Type} [CommRing O] {A : Over (Sp O)} [GrpObj A]
variable {N : ℕ} {R : Type} [CommRing R] [Algebra O R]

theorem GlobalTheory.AbelianPDiv.finrank_eq_of_field {K : Type} [Field K] [IsAlgClosed K] {B : Over (Sp K)} [GrpObj B]
    (hB : IsAbelianScheme B) {g : ℕ} (hg : SmoothOfRelativeDimension g B.hom) (hN : (N : K) ≠ 0)
    {S : Type} [CommRing S] [Algebra K S] (y : SpAlg K S ⟶ B)
    (h : IsPullback y.left (spMap (algebraMap K S)) (mulN B N).left η[B].left) :
    Module.finrank K S = N ^ (2 * g) := by sorry
