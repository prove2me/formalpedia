-- Prove2me | Theorems.hex_c8.hex_1b.Thm_LinearMap_singularValues_le_singularQuotient_of_mem_gram_leadingEigenSubspace
-- name    : LinearMap.singularValues_le_singularQuotient_of_mem_gram_leadingEigenSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:11:36.242183+00:00
-- url     : https://prove2.me/theorems/c81b5d2e-3c49-55a0-887a-95c29db27c23
-- title:
--   Linear Map: singular Values le singular Quotient of mem gram leading Eigen Subspace
-- statement:
--   On the leading eigenspace of the Gram operator `T†T`, every nonzero vector has singular quotient
--   at least the indexed singular value. This is the singular-value analogue of the leading-subspace
--   Rayleigh bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1322-L1339
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1322-L1339

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.singularValues_le_singularQuotient_of_mem_gram_leadingEigenSubspace
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n)
    {x : E}
    (hx : x ∈ T.isSymmetric_adjoint_comp_self.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2))
    (hx0 : x ≠ 0) :
    T.singularValues i ≤ singularQuotient T x := by sorry
