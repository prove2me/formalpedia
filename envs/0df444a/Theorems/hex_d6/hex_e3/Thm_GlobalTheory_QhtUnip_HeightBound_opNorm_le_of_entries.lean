-- Prove2me | Theorems.hex_d6.hex_e3.Thm_GlobalTheory_QhtUnip_HeightBound_opNorm_le_of_entries
-- name    : GlobalTheory.QhtUnip.HeightBound.opNorm_le_of_entries
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:05:10.101479+00:00
-- url     : https://prove2.me/theorems/d6e3691f-7bc4-5b4f-a2c4-c8f10f82f142
-- title:
--   Height Bound: op Norm le of entries
-- statement:
--   The Height Bound construction uses the op Norm le of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBoundedOfBoundedEntries.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBoundedOfBoundedEntries.lean#L14-L20

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_0f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ConjTransposeBoostMulSignatureMulBoost
import Definitions.hex_6f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedOfBoundedEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.QhtUnip GlobalTheory.QhtUnip.HeightBound
open scoped Matrix.Norms.L2Operator

theorem GlobalTheory.QhtUnip.HeightBound.opNorm_le_of_entries {m : Type} [Fintype m] [DecidableEq m] (y : Matrix m m ℂ) {c : ℝ}
    (h : ∀ i j, ‖y i j‖ ≤ c) : (opNorm y : ℝ) ≤ Real.sqrt (∑ _i : m, ∑ _j : m, c ^ 2) := by sorry
