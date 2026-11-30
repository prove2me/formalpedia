-- Prove2me | Theorems.hex_74.hex_30.Thm_pac_not_implies_online
-- name    : pac_not_implies_online
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T05:35:49.370601+00:00
-- url     : https://prove2.me/theorems/74302f45-4688-4b90-a424-889e35928960
-- title:
--   pac not implies online: pac not implies online
-- statement:
--   The pac not implies online construction uses the pac not implies online property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/FormalLearningTheory/Theorem/Separation.lean#L1083-L1116
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/FormalLearningTheory/Theorem/Separation.lean#L1083-L1116

module
public import Definitions.hex_22.hex_a2.Def_LeanPool_FormalLearningTheory_Criterion_Extended
public import Definitions.hex_0b.hex_92.Def_LeanPool_FormalLearningTheory_Complexity_Measurability
public import Definitions.hex_9f.hex_5b.Def_LeanPool_FormalLearningTheory_Complexity_Generalization_Tail
public import Definitions.hex_b6.hex_ab.Def_LeanPool_FormalLearningTheory_Theorem_Online
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Definitions.hex_db.hex_82.Def_LeanPool_FormalLearningTheory_Theorem_Separation
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
attribute [local instance] Classical.propDecidable
universe u v

theorem pac_not_implies_online :
    ∃ (X : Type) (_ : MeasurableSpace X) (C : ConceptClass X Bool),
      PACLearnable X C ∧ ¬ OnlineLearnable X Bool C := by sorry
