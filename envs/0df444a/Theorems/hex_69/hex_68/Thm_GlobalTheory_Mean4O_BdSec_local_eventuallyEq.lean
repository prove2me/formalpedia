-- Prove2me | Theorems.hex_69.hex_68.Thm_GlobalTheory_Mean4O_BdSec_local_eventuallyEq
-- name    : GlobalTheory.Mean4O.BdSec.local_eventuallyEq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:40:46.085135+00:00
-- url     : https://prove2.me/theorems/69686632-0d7f-5019-b692-5d74bdd99810
-- title:
--   Bd Sec: local eventually Eq
-- statement:
--   The Bd Sec construction uses the local eventually Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtLogNorm.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtLogNorm.lean#L110-L117

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_31.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableOnOfNormLeSumAbsLogAddLogLog
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
open GlobalTheory.Mean4O.BdSec
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ}
variable {r : X → ℝ}

theorem GlobalTheory.Mean4O.BdSec.local_eventuallyEq (hS : IsSection A L s) (hr : ∀ x, x ∉ bdry s → r x = rW L s x) (j : Fin A.n)
    {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target) (h0 : (A.chart j).symm y ∉ bdry s) :
    ∀ᶠ z in 𝓝 y, r ((A.chart j).symm z) = Real.exp 1 - 2 *
      (Real.log ‖s ((A.chart j).symm y) ((A.chart j).symm z)‖ - L.φ ((A.chart j).symm y) ((A.chart j).symm z)) := by sorry
