-- Prove2me | Theorems.hex_77.hex_70.Thm_GlobalTheory_TorsionForm_PullbackMain_slice_contDiff
-- name    : GlobalTheory.TorsionForm.PullbackMain.slice_contDiff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:38:34.196815+00:00
-- url     : https://prove2.me/theorems/777063a8-a03f-5f63-ae62-4d5027501df1
-- title:
--   Pullback Main: slice cont Diff
-- statement:
--   The Pullback Main construction uses the slice cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SliceContDiff.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SliceContDiff.lean#L20-L26

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_70.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionPullbackDifferentiableStatement
import Definitions.hex_fd.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaPieceSmoothStatement
import Definitions.hex_97.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPlusAdjointSmoothStatement
import Definitions.hex_45.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialPullbackDifferentiableStatement
import Definitions.hex_0b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplitStatement
import Definitions.hex_74.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondDerivativeHolomorphicSymmStatement
import Definitions.hex_c5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SliceContDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.PullbackMain

theorem GlobalTheory.TorsionForm.PullbackMain.slice_contDiff {m g : ℕ} {K : ℝ → (Fin g → ℂ) → (Fin g → ℂ) → Ext m →L[ℂ] Ext m}
    (hK : ContDiffOn ℝ ∞ (fun a : ℝ × (Fin g → ℂ) × (Fin g → ℂ) => K a.1 a.2.1 a.2.2) (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (z' : Fin g → ℂ) (w : Ext m) : ContDiff ℝ ∞ (fun y => K t y z' w) := by sorry
