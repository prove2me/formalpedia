-- Prove2me | Theorems.hex_9c.hex_92.Thm_UnstructuredDemand_matrixSqrt_continuity
-- name    : UnstructuredDemand.matrixSqrt_continuity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:55:28.453805+00:00
-- url     : https://prove2.me/theorems/9c9235ec-45e5-5134-b3a4-d9ff5f05df35
-- title:
--   Continuity of $A^{1/2}$ and $A^{-1/2}$ at a positive-definite matrix
-- statement:
--   Let $H$ be a real symmetric positive-definite $d\times d$ matrix, and write $H^{1/2}$ and $H^{-1/2}$ for its positive-definite square root and inverse square root (the platform's `matrixSqrt` and `matrixInvSqrt`, which return $0$ outside their natural domain).
--
--   1. The maps $A\mapsto A^{1/2}$ and $A\mapsto A^{-1/2}$ are continuous at $H$ when restricted to symmetric matrices $A$.
--   2. Every symmetric matrix $A$ sufficiently close to $H$ is itself positive definite, and for such $A$ the positive-definite square root $A^{1/2}$ exists, satisfies $A^{1/2}A^{1/2}=A$, and
--   $$
--   A^{-1/2}A^{1/2}=A^{1/2}A^{-1/2}=I .
--   $$
--
--   This is the matrix-analytic input behind the continuous-mapping steps $\hat H^{-1/2}\to_p H^{-1/2}$ and $\hat M\to_p M$ in the proof of Proposition 7: since the sample information matrix $\hat H$ is symmetric and $\hat H\to_p H$ with $H$ positive definite, its square roots converge in probability as well.
--
--   **Formalization Note** The restriction to symmetric matrices is necessary: `matrixSqrt` is defined through a positive-definite square root and returns $0$ at non-symmetric matrices, so it is not continuous at $H$ in the space of all matrices.
-- source:
--   arXiv:2601.05374v2 (From Unstructured Data to Demand Counterfactuals), proof of Proposition 7, p. 53 (PDF 54): steps Ĥ^{-1/2} →p H^{-1/2} and M̂ →p M.

import Definitions.hex_6f.hex_22.Def_UnstructuredDemand_Asymptotics

set_option autoImplicit false

open Filter Topology

namespace UnstructuredDemand

theorem matrixSqrt_continuity {d : ℕ} (H : Mat d d) (hH : IsPositiveDefinite H) :
    ContinuousWithinAt matrixSqrt {A : Mat d d | A.IsSymm} H ∧
    ContinuousWithinAt matrixInvSqrt {A : Mat d d | A.IsSymm} H ∧
    (∀ᶠ A in 𝓝[{A : Mat d d | A.IsSymm}] H, IsPositiveDefinite A ∧
      IsMatrixSqrt A (matrixSqrt A) ∧
      matrixInvSqrt A * matrixSqrt A = 1 ∧ matrixSqrt A * matrixInvSqrt A = 1) := by sorry

end UnstructuredDemand
