-- Prove2me | Theorems.hex_50.hex_d1.Thm_GlobalTheory_T_gammaNabla_mem_of_killing_polynomial
-- name    : GlobalTheory.T.gammaNabla_mem_of_killing_polynomial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:24:45.319009+00:00
-- url     : https://prove2.me/theorems/50d1c672-5245-5218-96c7-de9eb09e4b2b
-- title:
--   T: gamma Nabla mem of killing polynomial
-- statement:
--   The T construction uses the gamma Nabla mem of killing polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaNablaMemOfKillingPolynomialStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaNablaMemOfKillingPolynomialStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaNablaMemOfKillingPolynomial
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_d6.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaNablaMemOfKillingPolynomialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gammaNabla_mem_of_killing_polynomial : ∀ {k : Type} [Field k] {l n m : ℕ} [Fact l.Prime] [CharP k l] [NeZero n] {R : RingPG k l} (D : ModPG R n (Vc k m)) (i : ZMod n) (N : Submodule k⟦X⟧ (Vc k m)) (s : ℤ), CondC (D.γ i) N → EPoly (D.γ i) N s → ∀ x ∈ N, (∃ j : ℕ, ((nab (D.γ i)) ^ j) x ∈ sh s N) → nab (D.γ i) x ∈ sh s N := by sorry
