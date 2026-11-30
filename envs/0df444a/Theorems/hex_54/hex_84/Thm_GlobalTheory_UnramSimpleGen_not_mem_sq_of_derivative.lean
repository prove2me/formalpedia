-- Prove2me | Theorems.hex_54.hex_84.Thm_GlobalTheory_UnramSimpleGen_not_mem_sq_of_derivative
-- name    : GlobalTheory.UnramSimpleGen.not_mem_sq_of_derivative
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:11:08.323915+00:00
-- url     : https://prove2.me/theorems/54849f45-978b-58af-ab7d-11cd66f923fb
-- title:
--   Unram Simple Gen: not mem sq of derivative
-- statement:
--   The Unram Simple Gen construction uses the not mem sq of derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NotMemSqOfDerivative.lean#L6-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NotMemSqOfDerivative.lean#L6-L68

import Mathlib
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotMemSqOfDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.UnramSimpleGen

theorem GlobalTheory.UnramSimpleGen.not_mem_sq_of_derivative : ∀ (E E' : Type) [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra E E']
    (p : HeightOneSpectrum (𝓞 E)) (P : HeightOneSpectrum (𝓞 E')) (β : 𝓞 E') (f : Polynomial ℤ),
    f.Monic → Polynomial.aeval β f = 0 → Algebra.adjoin E {(β : E')} = ⊤ →
    (∀ x : 𝓞 E, algebraMap (𝓞 E) (𝓞 E') x ∈ P.asIdeal ↔ x ∈ p.asIdeal) →
    Polynomial.aeval β (Polynomial.derivative f) ∉ P.asIdeal →
    ∀ c : 𝓞 E, c ∉ p.asIdeal ^ 2 → algebraMap (𝓞 E) (𝓞 E') c ∉ P.asIdeal ^ 2 := by sorry
