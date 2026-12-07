-- Prove2me | Theorems.hex_8c.hex_51.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_main
-- name    : GlobalTheory.CompanionTheory.ParsC.GaussB.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:59.658109+00:00
-- url     : https://prove2.me/theorems/8c513f3f-6bd6-5f05-b127-1d4c867bf89d
-- title:
--   Gauss B: main
-- statement:
--   The Gauss B construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L186-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean#L186-L236

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.GaussB

theorem GlobalTheory.CompanionTheory.ParsC.GaussB.main : ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ v c : ℂ,
    (∀ w, 0 ≤ gw ε v w ∧ gw ε v w ≤ 1) ∧ Continuous (gw ε v) ∧ Continuous (G1 ε v c) ∧ Continuous (G2 ε v c) ∧
    (∀ w, |G1 ε v c w| ≤ B * ε * ‖c‖) ∧ (∀ w, |G2 ε v c w| ≤ B * ‖c‖ ^ 2) ∧
    Integrable (fun w => |G1 ε v c w|) ∧ (∫ w, |G1 ε v c w|) ≤ B * ‖c‖ / ε ∧
    Integrable (fun w => |G2 ε v c w|) ∧ (∫ w, |G2 ε v c w|) ≤ B * ‖c‖ ^ 2 := by sorry
