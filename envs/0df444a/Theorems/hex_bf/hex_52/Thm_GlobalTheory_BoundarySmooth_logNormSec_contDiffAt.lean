-- Prove2me | Theorems.hex_bf.hex_52.Thm_GlobalTheory_BoundarySmooth_logNormSec_contDiffAt
-- name    : GlobalTheory.BoundarySmooth.logNormSec_contDiffAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:25:52.701393+00:00
-- url     : https://prove2.me/theorems/bf52a9fb-fe8e-4aae-a3d4-765b2fcbdaa5
-- title:
--   Boundary Smooth: log Norm Sec cont Diff At
-- statement:
--   The Boundary Smooth construction uses the log Norm Sec cont Diff At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialBoundarySmooth.lean#L35-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialBoundarySmooth.lean#L35-L57

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialBoundarySmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal ContDiff Topology
open GlobalTheory GlobalTheory.BoundarySmooth
variable {d : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.BoundarySmooth.logNormSec_contDiffAt (A : FinHolAtlas d X) (L : LocPot X) (s : X → X → ℂ)
    (hL : IsPotential A L) (hs : IsSection A L s) (j : Fin A.n) (y : Fin d → ℂ)
    (hy : y ∈ (A.chart j).target) (hne : s ((A.chart j).symm y) ((A.chart j).symm y) ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => logNormSec L s ((A.chart j).symm w)) y := by sorry
