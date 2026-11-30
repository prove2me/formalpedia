-- Prove2me | Theorems.hex_6c.hex_18.Thm_uc_imp_pac
-- name    : uc_imp_pac
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T05:33:38.461516+00:00
-- url     : https://prove2.me/theorems/6c189c94-91e0-4c6a-a3db-e50eb77b6ac0
-- title:
--   uc imp pac: uc imp pac
-- statement:
--   Uniform convergence implies PAC learnability via ERM.
--       The ERM learner (which exists by ermLearn) achieves PAC learning when
--       uniform convergence holds.
--       This is the second half of vcdim_finite_imp_pac.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/FormalLearningTheory/Complexity/Generalization/Core.lean#L781-L877
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/FormalLearningTheory/Complexity/Generalization/Core.lean#L781-L877

module
public import Definitions.hex_61.hex_1d.Def_LeanPool_FormalLearningTheory_Criterion_Online
public import Definitions.hex_28.hex_43.Def_LeanPool_FormalLearningTheory_Criterion_PAC
public import Definitions.hex_de.hex_0b.Def_LeanPool_FormalLearningTheory_Complexity_Structures
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_84.hex_e7.Def_LeanPool_FormalLearningTheory_Complexity_Generalization_Core
set_option autoImplicit true
@[expose] public section
public section
universe u v

theorem uc_imp_pac (X : Type u) [MeasurableSpace X]
    (C : ConceptClass X Bool) (hC : C.Nonempty)
    (hUC : HasUniformConvergence X C) :
    PACLearnable X C := by sorry
