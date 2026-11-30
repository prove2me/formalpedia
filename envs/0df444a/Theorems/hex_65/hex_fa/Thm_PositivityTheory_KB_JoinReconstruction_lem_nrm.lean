-- Prove2me | Theorems.hex_65.hex_fa.Thm_PositivityTheory_KB_JoinReconstruction_lem_nrm
-- name    : PositivityTheory.KB.JoinReconstruction.lem_nrm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:26:41.590658+00:00
-- url     : https://prove2.me/theorems/65faf75f-55ff-5f12-8249-cf73117239e1
-- title:
--   Join Reconstruction: lem nrm
-- statement:
--   The Join Reconstruction construction uses the lem nrm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IteratedHeckeBounds/LemBound.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IteratedHeckeBounds/LemBound.lean#L15-L26

import Definitions.hex_dd.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_Lemmas
import Definitions.hex_20.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_LemBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.JoinReconstruction.lem_nrm (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ A : HS L N [⋀^Fin (k + 1)]→L[ℝ] ℝ,
    ‖A‖ ^ 2 ≤ K * ∑ v : Fin (k + 1) → Fin (Module.finrank ℝ (HS L N)),
      (A fun i => Module.finBasis ℝ (HS L N) (v i)) ^ 2 := by sorry
