-- Prove2me | Theorems.hex_62.hex_bd.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_integ_iS
-- name    : PositivityTheory.KB.LocalOverlapAverage.SimpM.integ_iS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:28:23.683949+00:00
-- url     : https://prove2.me/theorems/62bd1e57-cd42-4adb-873b-67e0236caa38
-- title:
--   Simp M: integ i S
-- statement:
--   The Simp M construction uses the integ i S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L160-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L160-L177

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem PositivityTheory.KB.LocalOverlapAverage.SimpM.integ_iS {q : ℕ} (μ : Measure V) [IsFiniteMeasureOnCompacts μ] (A : Fin (q + 1) → V →L[ℝ] V) {B : Set V} (hB : IsCompact B)
    (ω : V → V [⋀^Fin q]→L[ℝ] ℝ) (hω : ContinuousOn ω (KS A B))
    (w : (Fin (q + 1) → V) → Fin (q + 1) → V) (hw : Continuous w)
    (hwB : ∀ y ∈ Set.univ.pi (fun _ : Fin (q + 1) => B), w y ∈ Set.univ.pi fun _ => B) :
    Integrable (fun y => iS ω fun j => A j (w y j)) (Measure.pi fun _ : Fin (q + 1) => nm μ B) := by sorry
