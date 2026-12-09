-- Prove2me | Theorems.hex_9b.hex_88.Thm_DiazModulus_hankel_ker_generators_dependent_of_not_two_by_three_configuration
-- name    : DiazModulus.hankel_ker_generators_dependent_of_not_two_by_three_configuration
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:45.050418+00:00
-- url     : https://prove2.me/theorems/9b88f3af-2313-5c90-93ef-f4ff57beb422
-- title:
--   Theorem D, Step 2: without a configuration, two forms vanishing on F² with Hankel kernels w₁·P_{m−ρ} and w₂·P_{m−ρ} have proportional w₁, w₂
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. A *configuration* in a subspace $F \subseteq k[X]$ consists of linearly independent $x_1, x_2 \in k[X]$ and linearly independent $y_1, y_2, y_3 \in k[X]$ with $x_i y_j \in F$ for all $i, j$. $F^2$ is the span of the products $fg$ with $f, g \in F$. The *Hankel kernel* on $P_m$ of a $k$-linear form $\psi : k[X] \to k$ is $\{f \in P_m : \psi(fg) = 0 \text{ for all } g \in P_m\}$. Let $k$ be a field, $n \ge 6$, $m = 2n - 4$, $\rho \le m$, and let $F \subseteq P_m$ be a subspace of dimension $n$ with no configuration. Let $\psi_1, \psi_2$ be $k$-linear forms on $k[X]$ vanishing on $F^2$, with Hankel kernels $w_1 \cdot P_{m-\rho}$ and $w_2 \cdot P_{m-\rho}$ on $P_m$, where $w_1, w_2 \ne 0$. Then $w_1$ and $w_2$ are linearly dependent.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Step 2 (two kernels). Proved from DiazModulus.two_mul_finrank_le_two_mul_finrank_inf_hankel_ker_add_rank and DiazModulus.two_by_three_configuration_of_pencil_kernel. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Step 2: without a configuration, two `ψ ∈ (F²)^⊥` of the same rank `ρ` have proportional
kernel generators. -/
theorem hankel_ker_generators_dependent_of_not_two_by_three_configuration {k : Type*} [Field k] (n m ρ : ℕ) (hn : 6 ≤ n) (hm : m = 2 * n - 4) (hρ : ρ ≤ m)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1)) (hdim : Module.finrank k F = n)
    (hnc : ¬ ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F)
    (ψ₁ ψ₂ : k[X] →ₗ[k] k) (h₁ : ∀ f ∈ F * F, ψ₁ f = 0) (h₂ : ∀ f ∈ F * F, ψ₂ f = 0)
    (w₁ w₂ : k[X]) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hk₁ : ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ₁ (f * g) = 0) ↔ ∃ z ∈ degreeLT k (m + 1 - ρ), f = w₁ * z)
    (hk₂ : ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ₂ (f * g) = 0) ↔ ∃ z ∈ degreeLT k (m + 1 - ρ), f = w₂ * z) :
    ¬ LinearIndependent k ![w₁, w₂] := by
  sorry

end DiazModulus
