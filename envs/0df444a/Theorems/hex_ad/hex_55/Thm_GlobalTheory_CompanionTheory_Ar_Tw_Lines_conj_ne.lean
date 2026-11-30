-- Prove2me | Theorems.hex_ad.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_Tw_Lines_conj_ne
-- name    : GlobalTheory.CompanionTheory.Ar.Tw.Lines.conj_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:49:46.854068+00:00
-- url     : https://prove2.me/theorems/ad5591dc-2395-54c8-b277-a32cb3511c5f
-- title:
--   Lines: conj ne
-- statement:
--   The Lines construction uses the conj ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwLineSmoothConjInvariantGlue.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwLineSmoothConjInvariantGlue.lean#L86-L89

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_d2.hex_54.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwLineSmoothConjInvariantGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory GlobalTheory.CompanionTheory.Ar.Tw
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw GlobalTheory.CompanionTheory.Ar.Tw.Lines
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Tw.Lines.conj_ne {T : Type} {B : T → Type} {u : (Σ o, B o) → ℂ} {o : T} (h : ∃ i, u ⟨o, i⟩ ≠ 0) :
    ∃ i, (fun q => starRingEnd ℂ (u q)) ⟨o, i⟩ ≠ 0 := by sorry
