-- Prove2me | Theorems.hex_67.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_contDiffAt_realPeriods
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.contDiffAt_realPeriods
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:05:00.053136+00:00
-- url     : https://prove2.me/theorems/676c768c-b225-459a-bc14-2158285e792a
-- title:
--   Gram Smooth: cont Diff At real Periods
-- statement:
--   The Gram Smooth construction uses the cont Diff At real Periods property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramSmoothPunctured.lean#L228-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramSmoothPunctured.lean#L228-L234

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_d5.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChainA
import Definitions.hex_8f.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPunctured
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
open Matrix Filter Topology GroundTheory.Heights₂.Heights.Regular
open scoped ContDiff
variable {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.contDiffAt_realPeriods {n a : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n a g Λ)
    (b : Fin g ⊕ Fin g → Λ) {w : Fin n → ℂ} (hw : w ∈ logCover L.a_le) (s i : Fin g ⊕ Fin g) :
    ContDiffAt ℝ ∞ (fun w => realPeriods (fun i => L.P w (b i)) s i) w := by sorry
