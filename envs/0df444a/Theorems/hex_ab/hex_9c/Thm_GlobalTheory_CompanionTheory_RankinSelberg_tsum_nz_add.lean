-- Prove2me | Theorems.hex_ab.hex_9c.Thm_GlobalTheory_CompanionTheory_RankinSelberg_tsum_nz_add
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.tsum_nz_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:55.947261+00:00
-- url     : https://prove2.me/theorems/ab9cd7ee-2299-5334-a9ee-b0087eb7d6fb
-- title:
--   Rankin Selberg: tsum nz add
-- statement:
--   The Rankin Selberg construction uses the tsum nz add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegralAbsoluteConvergence.lean#L55-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegralAbsoluteConvergence.lean#L55-L62

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegralAbsoluteConvergence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Automorphic
open GroundTheory.Automorphic.Adele2
open Ad3 Ad3.R
open scoped NumberField.AdeleRing
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg

theorem GlobalTheory.CompanionTheory.RankinSelberg.tsum_nz_add {f : (Fin 2 → ℚ) → ℂ} (hf : Summable f) :
    ∑' ξ : NZ, f ξ.1 + f 0 = ∑' ξ, f ξ := by sorry
