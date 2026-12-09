-- Prove2me | Theorems.hex_c0.hex_9d.Thm_DiazModulus_exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree
-- name    : DiazModulus.exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:23:52.144683+00:00
-- url     : https://prove2.me/theorems/c09d2087-04b9-5272-9d09-ba1045596249
-- title:
--   Theorem D, Step 3: a form vanishing on F² with Hankel kernel w·P_{m−ρ}, deg w = ρ, induces ψ₀ on k[X]/(w) killing S² with ψ₀(xy) nondegenerate
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. $F^2$ is the span of the products $fg$ with $f, g \in F$. The *Hankel kernel* on $P_m$ of a $k$-linear form $\psi : k[X] \to k$ is $\{f \in P_m : \psi(fg) = 0 \text{ for all } g \in P_m\}$. For $w \ne 0$, $A = k[X]/(w)$ and $\bar u$ is the class of $u \in k[X]$. Let $k$ be a field, $\rho \le m$, $F \subseteq P_m$ a subspace, $w$ of degree exactly $\rho$ and $f_0$ coprime to $w$, with $wz \in F^2$ for every $z \in P_{2m-\rho}$. Let $\psi$ be a $k$-linear form vanishing on $F^2$ whose Hankel kernel on $P_m$ is $w \cdot P_{m-\rho}$, and let $S = \{s \in A : s \bar f_0 = \bar f \text{ for some } f \in F\}$. Then there is a $k$-linear form $\psi_0 : A \to k$ vanishing on $S^2$ such that $\psi_0(xy) = 0$ for all $y \in A$ implies $x = 0$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Step 3 (each ψ ∈ (F²)^⊥ induces ψ₀ ∈ A^* with ψ₀(S²) = 0, nondegenerate for ψ of rank ρ). Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Step 3, third bullet: a `ψ ∈ (F²)^⊥` of rank `ρ = deg w` induces `ψ₀ ∈ A^*` killing `S²`
with `(u, v) ↦ ψ₀(uv)` nondegenerate. -/
theorem exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree {k : Type*} [Field k] (m ρ : ℕ) (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1))
    (w f₀ : k[X]) (hw : w ≠ 0) (hρ : w.natDegree = ρ) (hρm : ρ ≤ m) (hf₀ : IsCoprime f₀ w)
    (hwF : ∀ z ∈ degreeLT k (2 * m + 1 - ρ), w * z ∈ F * F)
    (ψ : k[X] →ₗ[k] k) (hψ : ∀ f ∈ F * F, ψ f = 0)
    (hk : ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0) ↔ ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z)
    (S : Submodule k (AdjoinRoot w)) (hS : ∀ s : AdjoinRoot w, s ∈ S ↔ ∃ f ∈ F, AdjoinRoot.mk w f = s * AdjoinRoot.mk w f₀) :
    ∃ ψ₀ : AdjoinRoot w →ₗ[k] k, (∀ s ∈ S * S, ψ₀ s = 0) ∧
      ∀ x : AdjoinRoot w, (∀ y : AdjoinRoot w, ψ₀ (x * y) = 0) → x = 0 := by
  sorry

end DiazModulus
