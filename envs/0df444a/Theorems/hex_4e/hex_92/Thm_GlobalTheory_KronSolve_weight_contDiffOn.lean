-- Prove2me | Theorems.hex_4e.hex_92.Thm_GlobalTheory_KronSolve_weight_contDiffOn
-- name    : GlobalTheory.KronSolve.weight_contDiffOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:20:30.281123+00:00
-- url     : https://prove2.me/theorems/4e920649-9a64-5b21-bb3b-03a846d19131
-- title:
--   Kron Solve: weight cont Diff On
-- statement:
--   The Kron Solve construction uses the weight cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/WeightContDiffOn.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/WeightContDiffOn.lean#L23-L33

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_10.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OmFConnPf
import Definitions.hex_2c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_WeightContDiffOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.KronSolve
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.KronSolve.weight_contDiffOn (X : Data E r) (la L : Wt X.Ψ r) (ψ : Frame X.Ψ r → ℝ) (x0 : Frame X.Ψ r)
    (bb : ℝ) (hψ : ContDiffOn ℝ ∞ (fun z => ψ (cpt X x0 z)) (OmF X x0)) :
    ContDiffOn ℝ ∞ (weight X la L ψ x0 bb) (OmF X x0) := by sorry
