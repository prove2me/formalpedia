-- Prove2me | Theorems.hex_cf.hex_f5.Thm_GlobalTheory_ConjPoly_cyc_val_frob
-- name    : GlobalTheory.ConjPoly.cyc_val_frob
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:15:33.608057+00:00
-- url     : https://prove2.me/theorems/cff5f196-33a5-4b23-b61a-a79fe41403b1
-- title:
--   Conj Poly: cyc val frob
-- statement:
--   The Conj Poly construction uses the cyc val frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaCompatibleConjugationRepresentation.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertiaCompatibleConjugationRepresentation.lean#L59-L64

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_7c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCharpolyCoeffOfMatrix
import Definitions.hex_1e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IotaOQContinuousInjective
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_b9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCompatibleConjugationRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.AntiRamConj GlobalTheory.AntiLAdic
open GlobalTheory GlobalTheory.ConjPoly

theorem GlobalTheory.ConjPoly.cyc_val_frob {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ}
    [Fact l.Prime] {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)} (hl : ((l : ℕ) : 𝓞 F) ∉ v.asIdeal)
    (h : IsPlaceOver A v) {σ : G F Ω} (hσ : IsFrob A (normV v) σ) :
    ((cyc F Ω l σ : (Qbar l)ˣ) : Qbar l) = (normV v : Qbar l) := by sorry
