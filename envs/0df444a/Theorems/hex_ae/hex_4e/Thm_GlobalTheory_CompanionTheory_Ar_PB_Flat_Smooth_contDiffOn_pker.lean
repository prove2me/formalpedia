-- Prove2me | Theorems.hex_ae.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Flat_Smooth_contDiffOn_pker
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Flat.Smooth.contDiffOn_pker
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:10:34.149412+00:00
-- url     : https://prove2.me/theorems/ae4ebc77-510a-4ba2-b0f6-dcb05260fdf4
-- title:
--   Smooth: cont Diff On pker
-- statement:
--   The Smooth construction uses the cont Diff On pker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PolydiscPoissonSmooth.lean#L11-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PolydiscPoissonSmooth.lean#L11-L33

import Mathlib
import Definitions.hex_97.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas
import Definitions.hex_94.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PolydiscPoissonSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.PB.Flat
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Flat GlobalTheory.CompanionTheory.Ar.PB.Flat.Smooth

theorem GlobalTheory.CompanionTheory.Ar.PB.Flat.Smooth.contDiffOn_pker {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => pker ρ q.1 q.2)
      (Metric.ball (0 : ℂ) ρ ×ˢ (Set.univ : Set ℝ)) := by sorry
