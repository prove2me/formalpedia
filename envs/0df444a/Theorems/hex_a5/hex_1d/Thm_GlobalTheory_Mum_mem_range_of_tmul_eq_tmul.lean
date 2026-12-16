-- Prove2me | Theorems.hex_a5.hex_1d.Thm_GlobalTheory_Mum_mem_range_of_tmul_eq_tmul
-- name    : GlobalTheory.Mum.mem_range_of_tmul_eq_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:21:46.798335+00:00
-- url     : https://prove2.me/theorems/a51d6c07-9c49-52f1-8ce5-b7c4be72b2cb
-- title:
--   Mum: mem range of tmul eq tmul
-- statement:
--   The Mum construction uses the mem range of tmul eq tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemRangeAppTopOfFibreSquareProjectionsEq.lean#L12-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemRangeAppTopOfFibreSquareProjectionsEq.lean#L12-L45

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_f4.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRangeAppTopOfFibreSquareProjectionsEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.mem_range_of_tmul_eq_tmul {R A : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing A]
    [IsDomain A] [Algebra R A] (hinj : Function.Injective (algebraMap R A)) (a : A) (ha : IsIntegral R a)
    (h : algebraMap A (FractionRing A) a ⊗ₜ[R] (1 : FractionRing A) =
      (1 : FractionRing A) ⊗ₜ[R] algebraMap A (FractionRing A) a) :
    a ∈ Set.range (algebraMap R A) := by sorry
