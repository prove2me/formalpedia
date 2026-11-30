-- Prove2me | Theorems.hex_a7.hex_07.Thm_GlobalTheory_cutWeight_contDiffOn_mem_Icc
-- name    : GlobalTheory.cutWeight_contDiffOn_mem_Icc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:20:03.728534+00:00
-- url     : https://prove2.me/theorems/a7070bb7-c93f-42eb-ad9a-ec11701968dd
-- title:
--   Global Theory: cut Weight cont Diff On mem Icc
-- statement:
--   The Global Theory construction uses the cut Weight cont Diff On mem Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutWeightContDiffOnMemIcc.lean#L10-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutWeightContDiffOnMemIcc.lean#L10-L39

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_c5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutWeightContDiffOnMemIcc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory

theorem GlobalTheory.cutWeight_contDiffOn_mem_Icc : ∀ {ι : Type} [Fintype ι] {χ : ℝ → ℝ}, IsCutoff χ → ∀ (κ : ℝ) {R : ℝ}, 2 ≤ R →
    ∀ {U : Set (ι → ℂ)} {r : (ι → ℂ) → ℝ}, ContDiffOn ℝ ∞ r U → (∀ z ∈ U, Real.exp 1 ≤ r z) →
    ContDiffOn ℝ ∞ (cutWeight χ κ R r) U ∧ ∀ z ∈ U, cutWeight χ κ R r z ∈ Icc (0 : ℝ) 1 := by sorry
