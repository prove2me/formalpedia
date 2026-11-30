-- Prove2me | Theorems.hex_7c.hex_b1.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_ae_mem_pi
-- name    : PositivityTheory.KB.LocalOverlapAverage.SimpM.ae_mem_pi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:19:42.219817+00:00
-- url     : https://prove2.me/theorems/7cb1842f-3676-5b71-84e6-0f3cfd832d50
-- title:
--   Simp M: ae mem pi
-- statement:
--   The Simp M construction uses the ae mem pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L111-L116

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

theorem PositivityTheory.KB.LocalOverlapAverage.SimpM.ae_mem_pi (μ : Measure V) {B : Set V} (hB : MeasurableSet B) (hBt : μ B ≠ ⊤) (q : ℕ) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin (q + 1) => nm μ B), y ∈ Set.univ.pi fun _ => B := by sorry
