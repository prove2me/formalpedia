-- Prove2me | Theorems.hex_ce.hex_68.Thm_GlobalTheory_CodimDual_trace_mem_localization_iff
-- name    : GlobalTheory.CodimDual.trace_mem_localization_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:29.846999+00:00
-- url     : https://prove2.me/theorems/ce6868e6-d244-5554-bb90-c4d71e59cb76
-- title:
--   Codim Dual: trace mem localization iff
-- statement:
--   The Codim Dual construction uses the trace mem localization iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceMemLocalizationIffForallPrime.lean#L197-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceMemLocalizationIffForallPrime.lean#L197-L280

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_0a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemLocalizationIffForallPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.CodimDual

theorem GlobalTheory.CodimDual.trace_mem_localization_iff (A F K : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Field F] [Field K] [Algebra A F] [IsFractionRing A F] [Algebra F K] [Algebra A K] [IsScalarTower A F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] (hchar : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A))
    (p : Ideal A) [hp : p.IsPrime] (hp1 : p.height = 1) (t : A) (hpt : p = Ideal.span {t})
    (hdata : ∀ Q : Ideal (integralClosure A K), Q.IsPrime → Q.under A = p →
      ∃ (s : integralClosure A K) (e : ℕ), 1 ≤ e ∧ s ∈ Q ∧ (∀ y ∈ Q, ∃ c r, r ∉ Q ∧ r * y = c * s) ∧
        (∃ a r : integralClosure A K, a ∉ Q ∧ r ∉ Q ∧ r * algebraMap A _ t = a * s ^ e)) (z : K) :
    (∀ b : integralClosure A K, ∃ r c : A, r ∉ p ∧ algebraMap A F r * Algebra.trace F K (z * b) = algebraMap A F c) ↔
      ∀ Q : Ideal (integralClosure A K), Q.IsPrime → Q.under A = p →
        ∀ (s : integralClosure A K) (e : ℕ), 1 ≤ e → s ∈ Q → (∀ y ∈ Q, ∃ c r, r ∉ Q ∧ r * y = c * s) →
          (∃ a r : integralClosure A K, a ∉ Q ∧ r ∉ Q ∧ r * algebraMap A _ t = a * s ^ e) →
          ∃ c r : integralClosure A K, r ∉ Q ∧ (r : K) * ((s : K) ^ (e - 1) * z) = c := by sorry
