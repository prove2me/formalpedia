-- Prove2me | Theorems.hex_60.hex_4f.Thm_GlobalTheory_MomOne_FeUniq_const_of_funEq
-- name    : GlobalTheory.MomOne.FeUniq.const_of_funEq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:00:08.17569+00:00
-- url     : https://prove2.me/theorems/604f1ca3-3fcf-5fce-9c8a-a700c820cf98
-- title:
--   Fe Uniq: const of fun Eq
-- statement:
--   The Fe Uniq construction uses the const of fun Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConstantCoeffSubstEq.lean#L124-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConstantCoeffSubstEq.lean#L124-L191

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_f0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffSubstEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.FeUniq
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.FeUniq.const_of_funEq (e : ℂ_[q]⟦X⟧) (m : ℕ) (he0 : constantCoeff e = 0) (he1 : ‖coeff 1 e‖ = 1)
    (hm : ‖(m : ℂ_[q])‖ < 1) (h2 : 2 ≤ m) (ρ : ℂ_[q]⟦X⟧) (hρ : ρ ≠ 0) (h : ρ.subst e = ρ ^ m) :
    ∃ c : ℂ_[q], ρ = C c ∧ c ^ (m - 1) = 1 := by sorry
