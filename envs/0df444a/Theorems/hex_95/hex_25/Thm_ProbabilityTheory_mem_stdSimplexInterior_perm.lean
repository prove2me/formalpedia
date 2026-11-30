-- Prove2me | Theorems.hex_95.hex_25.Thm_ProbabilityTheory_mem_stdSimplexInterior_perm
-- name    : ProbabilityTheory.mem_stdSimplexInterior_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:17:29.53871+00:00
-- url     : https://prove2.me/theorems/952590a3-a5e4-4e8e-a16b-27f6ce4fc6d4
-- title:
--   Probability Theory: mem std Simplex Interior perm
-- statement:
--   Permuting coordinates preserves the positive-coordinate simplex interior.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Interior.lean#L43-L52
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Interior.lean#L43-L52

module
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_74.hex_f3.Def_StdSimplexMeasure_IntrinsicMeasure
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]

theorem ProbabilityTheory.mem_stdSimplexInterior_perm (σ : Equiv.Perm ι) (u : ι → ℝ) :
    (u ∘ σ) ∈ stdSimplexInterior ↔ u ∈ stdSimplexInterior := by sorry
