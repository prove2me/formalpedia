-- Prove2me | Theorems.hex_a3.hex_65.Thm_potential_one_step_bound
-- name    : potential_one_step_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T05:32:08.327431+00:00
-- url     : https://prove2.me/theorems/a36514a3-b318-4cc8-b6c6-ad8b407e5786
-- title:
--   potential one step bound: potential one step bound
-- statement:
--   Potential bound after one step: Φ' ≤ Φ · (1 - η·v).
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/FormalLearningTheory/PureMath/ApproxMinimax.lean#L292-L325
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/FormalLearningTheory/PureMath/ApproxMinimax.lean#L292-L325

module
public import Definitions.hex_32.hex_b2.Def_LeanPool_FormalLearningTheory_PureMath_KLDivergence
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_5e.hex_a6.Def_LeanPool_FormalLearningTheory_PureMath_ApproxMinimax
set_option autoImplicit true
@[expose] public section
public section
open Finset
noncomputable section

theorem potential_one_step_bound {R C : Type*} [Fintype C] [Nonempty C]
    (M : R → C → Bool) (η : ℝ) (hη : 0 ≤ η) (hη1 : η < 1) (v : ℝ)
    (hrow : ∀ q : FinitePMF C, ∃ r : R,
      v ≤ ∑ c, q.prob c * (if M r c then (1 : ℝ) else 0))
    (cfg : MWUConfig C) :
    (mwuUpdateWeights M η hη1 cfg (hrow cfg.toPMF).choose).potential ≤
    cfg.potential * (1 - η * v) := by sorry
