-- Prove2me | Theorems.hex_75.hex_73.Thm_GlobalTheory_TorsionForm_PullbackMain_curv_pullback
-- name    : GlobalTheory.TorsionForm.PullbackMain.curv_pullback
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:38:24.565144+00:00
-- url     : https://prove2.me/theorems/7573758e-2f69-57e6-8cd5-49378583b439
-- title:
--   Pullback Main: curv pullback
-- statement:
--   The Pullback Main construction uses the curv pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SliceContDiff.lean#L28-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SliceContDiff.lean#L28-L98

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

theorem GlobalTheory.TorsionForm.PullbackMain.curv_pullback {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {g n : ℕ} {B : Set E}
    {τ : E → Matrix (Fin g) (Fin g) ℂ} {h : Pt E g → ℝ}
    (hτ : IsPeriodMap B τ) (hh : ContDiffOn ℝ ∞ h (cov B g)) (hpos : ∀ P ∈ cov B g, 0 < h P)
    {B' : Set E'} {φ : E' → E} (hB' : IsOpen B') (hφ : DifferentiableOn ℂ φ B') (hmap : MapsTo φ B' B)
    (β : Fin n → E') {b : E'} (hb : b ∈ B') (u : ℝ) {f : (Fin g → ℂ) → Ext (n + n + g)}
    (hf : ContDiff ℝ ∞ f) (z : Fin g → ℂ) :
    curv (τ ∘ φ) (fun P => h (φ P.1, P.2)) β b u f z =
      curv τ h (fun i => fderiv ℂ φ b (β i)) (φ b) u f z := by sorry
