-- Prove2me | Theorems.hex_49.hex_75.Thm_GlobalTheory_CompanionTheory_HalfWt_strip_transport
-- name    : GlobalTheory.CompanionTheory.HalfWt.strip_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:36.192296+00:00
-- url     : https://prove2.me/theorems/4975790b-2d0c-5e45-90a4-78a366cacb2a
-- title:
--   Half Wt: strip transport
-- statement:
--   The Half Wt construction uses the strip transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StripTransport.lean#L13-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StripTransport.lean#L13-L91

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_a1.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StripTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex Set
open scoped ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWt

theorem GlobalTheory.CompanionTheory.HalfWt.strip_transport (F : ℍ → ℂ) :
    (IntegrableOn F strip ↔ IntegrableOn
      (fun p : ℝ × ℝ => F (ofComplex ((p.1 : ℂ) + p.2 * I)) * (((p.2⁻¹) ^ 2 : ℝ) : ℂ))
      (Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ))) ∧
    ∫ z in strip, F z = ∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ),
      F (ofComplex ((p.1 : ℂ) + p.2 * I)) * (((p.2⁻¹) ^ 2 : ℝ) : ℂ) := by sorry
