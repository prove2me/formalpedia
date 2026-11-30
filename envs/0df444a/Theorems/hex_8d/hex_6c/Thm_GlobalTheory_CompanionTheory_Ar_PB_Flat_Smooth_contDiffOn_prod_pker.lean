-- Prove2me | Theorems.hex_8d.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_PB_Flat_Smooth_contDiffOn_prod_pker
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Flat.Smooth.contDiffOn_prod_pker
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:10:47.606937+00:00
-- url     : https://prove2.me/theorems/8d6c7751-f909-4301-bf48-13b7c1238643
-- title:
--   Smooth: cont Diff On prod pker
-- statement:
--   The Smooth construction uses the cont Diff On prod pker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PolydiscPoissonSmooth.lean#L35-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PolydiscPoissonSmooth.lean#L35-L51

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

theorem GlobalTheory.CompanionTheory.Ar.PB.Flat.Smooth.contDiffOn_prod_pker {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffOn ℝ ∞ (fun q : (Fin n → ℂ) × (Fin n → ℝ) => ∏ i, pker ρ (q.1 i) (q.2 i))
      (Metric.ball (0 : Fin n → ℂ) ρ ×ˢ (Set.univ : Set (Fin n → ℝ))) := by sorry
