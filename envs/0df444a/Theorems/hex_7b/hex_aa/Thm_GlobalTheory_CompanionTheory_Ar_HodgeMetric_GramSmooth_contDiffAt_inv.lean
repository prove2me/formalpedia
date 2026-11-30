-- Prove2me | Theorems.hex_7b.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_contDiffAt_inv
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.contDiffAt_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:59:54.674397+00:00
-- url     : https://prove2.me/theorems/7baa7e32-aa6d-5428-864f-bc8c273dd821
-- title:
--   Gram Smooth: cont Diff At inv
-- statement:
--   The Gram Smooth construction uses the cont Diff At inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramSmoothPunctured.lean#L118-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramSmoothPunctured.lean#L118-L130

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

theorem GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.contDiffAt_inv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : WithTop ℕ∞} {M : X → Matrix ι ι ℝ} {x : X}
    (h : ∀ i j, ContDiffAt ℝ m (fun y => M y i j) x) (hx : (M x).det ≠ 0) (i j : ι) :
    ContDiffAt ℝ m (fun y => (M y)⁻¹ i j) x := by sorry
