-- Prove2me | Theorems.hex_66.hex_7d.Thm_GlobalTheory_CompanionTheory_RankinSelberg_sFA_eq
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.sFA_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:36.422079+00:00
-- url     : https://prove2.me/theorems/667da414-b371-5fd4-8b7f-362d44701484
-- title:
--   Rankin Selberg: s FA eq
-- statement:
--   The Rankin Selberg construction uses the s FA eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegralAbsoluteConvergence.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegralAbsoluteConvergence.lean#L26-L30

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

theorem GlobalTheory.CompanionTheory.RankinSelberg.sFA_eq (Φ : (Fin 2 → 𝔸[ℚ]) → ℂ) :
    sFA Φ = rightTranslate (w0⁻¹ : GL (Fin 2) 𝔸[ℚ]) (adelicFourier2 ℚ Φ) := by sorry
