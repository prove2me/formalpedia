-- Prove2me | Theorems.hex_c7.hex_03.Thm_GlobalTheory_DualPairCompare_smoothAlong_iff
-- name    : GlobalTheory.DualPairCompare.smoothAlong_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:55:29.80068+00:00
-- url     : https://prove2.me/theorems/c7035d7d-0bcb-586f-b8b4-348fff1f92c5
-- title:
--   Dual Pair Compare: smooth Along iff
-- statement:
--   The Dual Pair Compare construction uses the smooth Along iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContinuousOfIsTheta.lean#L124-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContinuousOfIsTheta.lean#L124-L128

import Mathlib
import Definitions.hex_4e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CoordDnApply
import Definitions.hex_4b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfIsTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.DualPairCompare.smoothAlong_iff {m n : ℕ} (f : Matrix (Fin m) (Fin n) (AE D) → ℂ) :
    SmoothAlong (fun z => z.map (finPart D) = 0) f ↔ ∀ w, ContDiff ℝ ∞ fun p => f (w + realMat D m n p) := by sorry
