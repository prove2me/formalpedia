-- Prove2me | Theorems.hex_a0.hex_2e.Thm_GlobalTheory_ringHom_eq_of_comap_eq_unramified_degree_one
-- name    : GlobalTheory.ringHom_eq_of_comap_eq_unramified_degree_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:48:37.129469+00:00
-- url     : https://prove2.me/theorems/a02e744f-6321-51a9-b986-5c23ca5fb71d
-- title:
--   Global Theory: ring Hom eq of comap eq unramified degree one
-- statement:
--   The Global Theory construction uses the ring Hom eq of comap eq unramified degree one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RingHomEqOfComapEqUnramifiedDegreeOne.lean#L7-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RingHomEqOfComapEqUnramifiedDegreeOne.lean#L7-L84

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RingHomEqOfComapEqUnramifiedDegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.ringHom_eq_of_comap_eq_unramified_degree_one
    (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] (φ ψ : E →+* K)
    (w : HeightOneSpectrum (𝓞 K)) (Q : HeightOneSpectrum (𝓞 E)) (p : ℕ) (hp : p.Prime)
    (hN : Ideal.absNorm Q.asIdeal = p) (hsq : ((p : ℕ) : 𝓞 E) ∉ Q.asIdeal ^ 2)
    (hφ : ∀ r : 𝓞 E, r ∈ Q.asIdeal ↔ RingOfIntegers.mapRingHom φ r ∈ w.asIdeal)
    (hψ : ∀ r : 𝓞 E, r ∈ Q.asIdeal ↔ RingOfIntegers.mapRingHom ψ r ∈ w.asIdeal) :
    φ = ψ := by sorry
