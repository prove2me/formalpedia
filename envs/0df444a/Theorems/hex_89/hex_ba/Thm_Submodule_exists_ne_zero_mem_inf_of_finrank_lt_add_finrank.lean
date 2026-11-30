-- Prove2me | Theorems.hex_89.hex_ba.Thm_Submodule_exists_ne_zero_mem_inf_of_finrank_lt_add_finrank
-- name    : Submodule.exists_ne_zero_mem_inf_of_finrank_lt_add_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:11:11.645678+00:00
-- url     : https://prove2.me/theorems/89baae57-82d9-5af2-af0a-1f5d567d0e1f
-- title:
--   Submodule: exists ne zero mem inf of finrank lt add finrank
-- statement:
--   If two finite-dimensional subspaces have dimensions whose sum exceeds the ambient dimension, then
--   their intersection contains a nonzero vector. This is the dimension-counting step in the
--   Courant-Fischer min-max proof.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L51-L67
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L51-L67

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]

theorem Submodule.exists_ne_zero_mem_inf_of_finrank_lt_add_finrank (U V : Submodule 𝕜 E)
    (h : finrank 𝕜 E < finrank 𝕜 U + finrank 𝕜 V) :
    ∃ x : E, x ∈ U ∧ x ∈ V ∧ x ≠ 0 := by sorry
