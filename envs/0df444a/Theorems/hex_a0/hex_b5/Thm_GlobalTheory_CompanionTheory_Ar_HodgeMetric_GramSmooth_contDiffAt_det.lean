-- Prove2me | Theorems.hex_a0.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_contDiffAt_det
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.contDiffAt_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:59:54.572663+00:00
-- url     : https://prove2.me/theorems/a0b504e2-49c6-5855-89c0-4a503fa8f5d0
-- title:
--   Gram Smooth: cont Diff At det
-- statement:
--   The Gram Smooth construction uses the cont Diff At det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramSmoothPunctured.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramSmoothPunctured.lean#L111-L116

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

theorem GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.contDiffAt_det {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : WithTop ℕ∞} {M : X → Matrix ι ι ℝ} {x : X}
    (h : ∀ i j, ContDiffAt ℝ m (fun y => M y i j) x) : ContDiffAt ℝ m (fun y => (M y).det) x := by sorry
