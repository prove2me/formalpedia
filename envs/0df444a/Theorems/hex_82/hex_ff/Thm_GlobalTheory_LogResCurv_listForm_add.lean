-- Prove2me | Theorems.hex_82.hex_ff.Thm_GlobalTheory_LogResCurv_listForm_add
-- name    : GlobalTheory.LogResCurv.listForm_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:54:06.218913+00:00
-- url     : https://prove2.me/theorems/82ff2e48-338a-5245-93cc-b356ed113ced
-- title:
--   Log Res Curv: list Form add
-- statement:
--   The Log Res Curv construction uses the list Form add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySectionPullbackBound.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySectionPullbackBound.lean#L64-L69

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExists
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshPullbackHolomorphic
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotential
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBdPullbackBoundary
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open ReciprocityTheory.AnForm.P GlobalTheory.Mean4O
open scoped ENNReal
open GlobalTheory GlobalTheory.LogResCurv
noncomputable section
variable {e : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem GlobalTheory.LogResCurv.listForm_add (B : FinHolAtlas e Y) {Z : Set Y} {r : Y → ℝ} {Om θ : LocPot Y} {K : ℝ} {u : Y → ℝ}
    (hθ : IsPotential B θ) (h1 : IsPsh B (Om.rsmul K + θ)) (h2 : IsPsh B (Om.rsmul K + θ.rsmul (-1)))
    (hu : B.Smooth u) (hb : ∀ x, x ∉ Z → -(K * Real.log (r x)) ≤ u x ∧ u x ≤ 0)
    (hp : IsPsh B (θ + LocPot.ofFun u)) : ListForm B Z r Om K (θ + LocPot.ofFun u) := by sorry
