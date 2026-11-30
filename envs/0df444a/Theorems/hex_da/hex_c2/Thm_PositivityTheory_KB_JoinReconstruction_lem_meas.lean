-- Prove2me | Theorems.hex_da.hex_c2.Thm_PositivityTheory_KB_JoinReconstruction_lem_meas
-- name    : PositivityTheory.KB.JoinReconstruction.lem_meas
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:25:10.673633+00:00
-- url     : https://prove2.me/theorems/dac20d5d-24db-5c00-ae99-7468b24cc8a3
-- title:
--   Join Reconstruction: lem meas
-- statement:
--   The Join Reconstruction construction uses the lem meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IteratedHeckeBounds/LemBound.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IteratedHeckeBounds/LemBound.lean#L28-L35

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

theorem PositivityTheory.KB.JoinReconstruction.lem_meas {k : ℕ} (d : Dom L N) {ω₁ : Form (HS L N) (k + 1)} (h1 : ContinuousOn ω₁ (Pos L N)) :
    AEStronglyMeasurable (fun x => fr ω₁ (ofS L N x)) (d.μ.restrict d.D) := by sorry
