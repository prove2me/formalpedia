-- Prove2me | Theorems.hex_7e.hex_01.Thm_GlobalTheory_BK_Cycle_norm_constantCoeff_eq_one_of_cycle
-- name    : GlobalTheory.BK.Cycle.norm_constantCoeff_eq_one_of_cycle
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:08:22.476339+00:00
-- url     : https://prove2.me/theorems/7e0140e2-4b9f-4456-8f2b-bd8d5aae6022
-- title:
--   Cycle: norm constant Coeff eq one of cycle
-- statement:
--   The Cycle construction uses the norm constant Coeff eq one of cycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L306-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L306-L400

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.BK.Cycle.norm_constantCoeff_eq_one_of_cycle (K : Type) [NormedField K] [IsUltrametricDist K]
    (l e a M N : ℕ) [Fact l.Prime] [NeZero a] (he : 0 < e) (hl0 : (l : K) ≠ 0)
    (hl : ‖(l : K)‖ < 1) (Δ k k' : ZMod a → K⟦X⟧) (hΔ : ∀ τ n, ‖coeff n (Δ τ)‖ ≤ 1)
    (hΔ1 : ∀ τ, ∃ n, ‖coeff n (Δ τ)‖ = 1) (hk : ∀ τ n, ‖coeff n (k τ)‖ ≤ 1)
    (hk' : ∀ τ n, ‖coeff n (k' τ)‖ ≤ 1) (hkk : ∀ τ, k τ * k' τ = E K l e ^ N)
    (hcyc : ∀ τ, Δ τ * k τ = E K l e ^ M * frob K l (Δ (τ - 1))) (τ : ZMod a) :
    ‖constantCoeff (Δ τ)‖ = 1 := by sorry
