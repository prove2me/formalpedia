-- Prove2me | Theorems.hex_77.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Giv_continuous_normSec
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.continuous_normSec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:05:06.328129+00:00
-- url     : https://prove2.me/theorems/7700341c-b3df-57a4-8459-e197377e5fa0
-- title:
--   Giv: continuous norm Sec
-- statement:
--   The Giv construction uses the continuous norm Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsCompactRWSublevel.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsCompactRWSublevel.lean#L8-L19

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_07.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactRWSublevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv

theorem GlobalTheory.CompanionTheory.Ar.Giv.continuous_normSec {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (L : LocPot X) (s : X → X → ℂ) (hL : IsPotential A L) (hS : IsSection A L s) :
    Continuous (fun y => ‖s y y‖ * Real.exp (-L.φ y y)) := by sorry
