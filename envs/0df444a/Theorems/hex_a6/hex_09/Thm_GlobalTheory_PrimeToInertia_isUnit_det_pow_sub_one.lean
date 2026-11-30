-- Prove2me | Theorems.hex_a6.hex_09.Thm_GlobalTheory_PrimeToInertia_isUnit_det_pow_sub_one
-- name    : GlobalTheory.PrimeToInertia.isUnit_det_pow_sub_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:24:12.26907+00:00
-- url     : https://prove2.me/theorems/a609ee23-fbdc-5548-bbf8-b34b191dceb3
-- title:
--   Prime To Inertia: is Unit det pow sub one
-- statement:
--   The Prime To Inertia construction uses the is Unit det pow sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAlgebraMapPadicInt.lean#L199-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAlgebraMapPadicInt.lean#L199-L212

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

theorem GlobalTheory.PrimeToInertia.isUnit_det_pow_sub_one {O : Type} [CommRing O] [IsLocalRing O] {l : ℕ} (hl : l.Prime)
    (hO : (l : O) ∈ maximalIdeal O) {r : ℕ} (M : Matrix (Fin r) (Fin r) O) (h : IsUnit (M - 1).det) (n : ℕ) :
    IsUnit (M ^ (l ^ n) - 1).det := by sorry
