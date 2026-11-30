-- Prove2me | Theorems.hex_95.hex_ec.Thm_LinearMap_eckartYoungMirsky_hdp
-- name    : LinearMap.eckartYoungMirsky_hdp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:13:43.666196+00:00
-- url     : https://prove2.me/theorems/95ec0529-425b-5896-a98f-14a05b3cd3a9
-- title:
--   Linear Map: eckart Young Mirsky hdp
-- statement:
--   HDP Theorem 4.1.13, Eckart-Young-Mirsky theorem, in zero-based singular-value indexing.
--
--   The hypothesis `finrank 𝕜 T.range = n` says that `T` has rank `n`, equivalently exactly `n`
--   nonzero singular values. Thus, for every `k ≤ n`, there is an exact-rank-`k` map attaining
--   operator-norm error `T.singularValues k`, i.e. HDP's `s_{k+1}` with the endpoint convention
--   `s_{n+1} = 0`. The competitors are also required to have rank exactly `k`, matching the statement
--   of Theorem 4.1.13.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L356-L390
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/EYM.lean#L356-L390

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

theorem LinearMap.eckartYoungMirsky_hdp
    (T : E →ₗ[𝕜] F) {n k : ℕ} (hTrank : finrank 𝕜 T.range = n)
    (hk : k ≤ n) :
    ∃ B : E →ₗ[𝕜] F,
      finrank 𝕜 B.range = k ∧
        ‖(T - B).toContinuousLinearMap‖ = T.singularValues k ∧
          ∀ C : E →ₗ[𝕜] F, finrank 𝕜 C.range = k →
            T.singularValues k ≤ ‖(T - C).toContinuousLinearMap‖ := by sorry
