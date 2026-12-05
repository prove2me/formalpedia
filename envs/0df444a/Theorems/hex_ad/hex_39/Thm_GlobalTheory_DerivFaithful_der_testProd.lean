-- Prove2me | Theorems.hex_ad.hex_39.Thm_GlobalTheory_DerivFaithful_der_testProd
-- name    : GlobalTheory.DerivFaithful.der_testProd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:24:49.598075+00:00
-- url     : https://prove2.me/theorems/ad39e01c-ef42-5562-bf7c-b2170b53ee84
-- title:
--   Deriv Faithful: der test Prod
-- statement:
--   The Deriv Faithful construction uses the der test Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaithfulOfDerivationsDualFamily.lean#L168-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaithfulOfDerivationsDualFamily.lean#L168-L201

import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamily
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory
open GlobalTheory.DerivFaithful
variable {U A ι : Type} [Ring U] [Algebra ℂ U] [CommRing A] [Algebra ℂ A]

theorem GlobalTheory.DerivFaithful.der_testProd [DecidableEq ι] (D : A →ₗ[ℂ] A) (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (χ : A →ₐ[ℂ] ℂ) (a : ι → A) (ha : ∀ j, χ (a j) = 0) (k : ι)
    (hδ : ∀ j, χ (D (a j)) = if k = j then 1 else 0) (β : Multiset ι) :
    D (testProd a β) - algebraMap ℂ A (β.count k) * testProd a (β.erase k)
      ∈ (RingHom.ker χ) ^ (Multiset.card β) := by sorry
