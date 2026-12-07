-- Prove2me | Theorems.hex_d3.hex_5b.Thm_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_differentiableOn_mellin
-- name    : GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.differentiableOn_mellin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:29.522061+00:00
-- url     : https://prove2.me/theorems/d35b672f-ebf2-5c6b-b9cd-7e5ba9b39d7b
-- title:
--   Rankin Selberg Mellin Continuation: differentiable On mellin
-- statement:
--   The Rankin Selberg Mellin Continuation construction uses the differentiable On mellin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L140-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L140-L234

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

theorem GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.differentiableOn_mellin {G : Fˣ → ℂ} (hG : Continuous G) {C B τ : ℝ}
    (hb : ∀ a, ‖G a‖ ≤ C * (modulus (a : F) : ℝ) ^ τ)
    (hsupp : ∀ a, G a ≠ 0 → (modulus (a : F) : ℝ) ≤ B) :
    DifferentiableOn ℂ (fun s => ∫ a, G a * mp a s ∂multHaar F) {s | -τ < s.re} := by sorry
