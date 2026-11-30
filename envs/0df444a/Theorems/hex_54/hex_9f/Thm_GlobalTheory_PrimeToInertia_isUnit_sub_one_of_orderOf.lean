-- Prove2me | Theorems.hex_54.hex_9f.Thm_GlobalTheory_PrimeToInertia_isUnit_sub_one_of_orderOf
-- name    : GlobalTheory.PrimeToInertia.isUnit_sub_one_of_orderOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:28:38.907083+00:00
-- url     : https://prove2.me/theorems/549fddc0-b802-411a-9017-acf63457425c
-- title:
--   Prime To Inertia: is Unit sub one of order Of
-- statement:
--   The Prime To Inertia construction uses the is Unit sub one of order Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAlgebraMapPadicInt.lean#L214-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAlgebraMapPadicInt.lean#L214-L230

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_4f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCohomologyVanishesOfPrimeToLNormalNoInStatement
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.PrimeToInertia
open GlobalTheory.TameInertiaGen
open IsLocalRing

theorem GlobalTheory.PrimeToInertia.isUnit_sub_one_of_orderOf {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {l q : ℕ}
    (hlq : Nat.Coprime l q) (hq : 1 < q) (hO : (l : O) ∈ maximalIdeal O) (ζ : Oˣ) (h : orderOf ζ = q) :
    IsUnit ((ζ : O) - 1) := by sorry
