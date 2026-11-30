-- Prove2me | Theorems.hex_b8.hex_83.Thm_GlobalTheory_PrimeToInertia_eq_zero_of_fixed
-- name    : GlobalTheory.PrimeToInertia.eq_zero_of_fixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:23:38.530289+00:00
-- url     : https://prove2.me/theorems/b8837d9e-f904-502d-8dec-7113f61a53d7
-- title:
--   Prime To Inertia: eq zero of fixed
-- statement:
--   The Prime To Inertia construction uses the eq zero of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAlgebraMapPadicInt.lean#L294-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAlgebraMapPadicInt.lean#L294-L308

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_4f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCohomologyVanishesOfPrimeToLNormalNoInStatement
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {Γ O Λ B : Type} [Group Γ] [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ] [Algebra O Λ]
  [IsLocalHom (algebraMap O Λ)] [AddCommGroup B] [Module Λ B] {r : ℕ}
omit [IsLocalRing O] [IsLocalRing Λ] [IsLocalHom (algebraMap O Λ)]

theorem GlobalTheory.PrimeToInertia.eq_zero_of_fixed (ρ : Γ →* GL (Fin r) O) (κ : Γ →* Λˣ) {j : Γ} (hκ : κ j = 1)
    (hρ : IsUnit (((ρ j : GL (Fin r) O) : Matrix (Fin r) (Fin r) O) - 1).det) (m : Fin r → B)
    (hm : repOn ρ κ B j m = m) : m = 0 := by sorry
