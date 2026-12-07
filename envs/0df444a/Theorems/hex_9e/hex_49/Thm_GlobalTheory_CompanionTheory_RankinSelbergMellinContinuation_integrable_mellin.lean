-- Prove2me | Theorems.hex_9e.hex_49.Thm_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_integrable_mellin
-- name    : GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.integrable_mellin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:11.525495+00:00
-- url     : https://prove2.me/theorems/9e495c9d-eb83-5d1e-a94e-5e5b77480a27
-- title:
--   Rankin Selberg Mellin Continuation: integrable mellin
-- statement:
--   The Rankin Selberg Mellin Continuation construction uses the integrable mellin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L111-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L111-L138

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.GodementSectionLocal
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ENNReal ComplexConjugate
open Ad3
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.integrable_mellin {G : Fˣ → ℂ} (hG : Continuous G) {C B τ : ℝ}
    (hb : ∀ a, ‖G a‖ ≤ C * (modulus (a : F) : ℝ) ^ τ)
    (hsupp : ∀ a, G a ≠ 0 → (modulus (a : F) : ℝ) ≤ B) {s : ℂ} (hs : -τ < s.re) :
    Integrable (fun a => G a * mp a s) (multHaar F) := by sorry
