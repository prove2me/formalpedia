-- Prove2me | Theorems.hex_76.hex_da.Thm_SubspaceTheorem_padic_norm_bound_mulVec
-- name    : SubspaceTheorem.padic_norm_bound_mulVec
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-11-27T10:13:41.747583+00:00
-- url     : https://prove2.me/theorems/76dac140-b2ab-4bc7-bfc6-0fac37b3a4e6
-- title:
--   p-adic Norm Bound for Integer Matrix-Vector Products
-- statement:
--   Let $p$ be a prime, let $n \ge 1$, let $M \in M_n(\mathbb{Q}_p)$, and let $\mathbf{x} = (x_1, \dots, x_n) \in \mathbb{Z}^n$. Then for every index $1 \le i \le n$,
--
--   $$
--   \bigl|(M\mathbf{x})_i\bigr|_p \;\le\; \max_{1 \le k \le n} |M_{ik}|_p,
--   $$
--
--   where $|{\cdot}|_p$ is the normalized $p$-adic absolute value. This holds because integers have $p$-adic norm at most $1$ (i.e. $|x_j|_p \le 1$ for all $x_j \in \mathbb{Z}$), and the ultrametric inequality reduces the $p$-adic norm of the dot product to the maximum of coefficient norms. This is the $p$-adic counterpart of the archimedean row-sum bound `norm_bound_mulVec`, and is used to control each $p$-adic linear form on integer input in the Subspace Theorem.
--
--   **Formalization Note** The integer vector $\mathbf{x}$ is coerced coordinate-wise to `Fin n → ℚ_[p]`. The maximum uses `Finset.univ.sup'` with the nonemptiness witness `haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩`.
-- source:
--   H. P. Schlickewei, The p-adic Thue–Siegel–Roth–Schmidt theorem, Arch. Math. 29 (1977), 267–270; standard p-adic analysis.

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

namespace SubspaceTheorem

theorem padic_norm_bound_mulVec
    (n : ℕ) (hn : 1 ≤ n)
    (p : ℕ) [hp : Fact p.Prime]
    (M : Matrix (Fin n) (Fin n) ℚ_[p])
    (x : Fin n → ℤ) :
    ∀ i : Fin n,
      ‖M.mulVec (fun j => (x j : ℚ_[p])) i‖ ≤
        (haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        Finset.univ.sup' Finset.univ_nonempty (fun k => ‖M i k‖)) := by sorry

end SubspaceTheorem
