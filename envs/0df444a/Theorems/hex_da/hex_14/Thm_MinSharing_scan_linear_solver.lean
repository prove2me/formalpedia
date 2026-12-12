-- Prove2me | Theorems.hex_da.hex_14.Thm_MinSharing_scan_linear_solver
-- name    : MinSharing.scan_linear_solver
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T01:23:30.285295+00:00
-- url     : https://prove2.me/theorems/da140727-a77d-5967-aec4-4bcd448b61d2
-- title:
--   Fixed-size linear feasibility with witness extraction in the real-RAM scan calculus
-- statement:
--   For any fixed finite row and column index types $I,J$, there is a total function $s$ of real matrices $A$ and right-hand sides $b$ satisfying
--   $$\left(\exists y\in\mathbb R^J,\ Ay\le b\right)\ \Longrightarrow\ A\,s(A,b)\le b.$$
--   If every entry of $A$ and $b$ has a scan computation with cost bound $T$ on a common source, each output coordinate has the same asymptotic cost bound. The function is uniform across sources, and its behavior on infeasible systems is unrestricted.
--
--   This is the fixed-size linear programming subroutine in the search over consumption graphs. It supplies an allocation witness and also permits a feasibility test by checking that witness.
-- source:
--   Sandomirskiy and Segal-Halevi, Efficient Fair Division with Minimal Sharing, https://arxiv.org/pdf/1908.01669v3, p.14, proof of Theorem 3.6(a), step 3, auxiliary generalization of the constant-size LP step to arbitrary fixed finite dimensions.

import Definitions.hex_10.hex_3d.Def_MinSharing_CostedScan
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace MinSharing
open Scan

theorem scan_linear_solver (I J : Type) [Fintype I] [Fintype J] :
    ∃ solve : (I → J → ℝ) → (I → ℝ) → (J → ℝ),
      (∀ (A : I → J → ℝ) (b : I → ℝ), (∃ y : J → ℝ, ∀ i, ∑ j, A i j * y j ≤ b i) →
        ∀ i, ∑ j, A i j * solve A b j ≤ b i) ∧
      ∀ {X L : Type} (S : Source X L) (T : X → ℕ) (A : X → I → J → ℝ) (b : X → I → ℝ),
        (∀ i j, Can S T (fun x => A x i j)) → (∀ i, Can S T (fun x => b x i)) →
        ∀ j, Can S T (fun x => solve (A x) (b x) j) := by sorry

end MinSharing
