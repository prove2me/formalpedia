-- Prove2me | Theorems.hex_c5.hex_62.Thm_GlobalTheory_TorsionForm_Pullback_hasFDerivAt_apply_of_vanish
-- name    : GlobalTheory.TorsionForm.Pullback.hasFDerivAt_apply_of_vanish
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:42:08.192998+00:00
-- url     : https://prove2.me/theorems/c5621dc5-f0ba-48b2-9a25-962cacb4fcf4
-- title:
--   Pullback: has FDeriv At apply of vanish
-- statement:
--   The Pullback construction uses the has FDeriv At apply of vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialPullbackDifferentiable.lean#L14-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialPullbackDifferentiable.lean#L14-L42

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_ef.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialPullbackDifferentiable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback

theorem GlobalTheory.TorsionForm.Pullback.hasFDerivAt_apply_of_vanish {X V F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : X → V → F) (hlin : ∀ x, IsLinearMap ℝ (L x)) (x₀ : X)
    (hL : ∀ v, DifferentiableAt ℝ (fun x => L x v) x₀)
    (u : X → V) (u' : X →L[ℝ] V) (hu : HasFDerivAt u u' x₀) (hu0 : u x₀ = 0) :
    ∃ D : X →L[ℝ] F, HasFDerivAt (fun x => L x (u x)) D x₀ ∧ ∀ w, D w = L x₀ (u' w) := by sorry
