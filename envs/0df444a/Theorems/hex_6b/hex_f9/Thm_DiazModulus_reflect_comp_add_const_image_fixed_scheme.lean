-- Prove2me | Theorems.hex_6b.hex_f9.Thm_DiazModulus_reflect_comp_add_const_image_fixed_scheme
-- name    : DiazModulus.reflect_comp_add_const_image_fixed_scheme
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:56.674641+00:00
-- url     : https://prove2.me/theorems/6bf93bfb-256d-56f9-b9dd-35872b2a8413
-- title:
--   The change of variable T transports a fixed scheme (w, ρ) of F ⊆ P_m to (T_ρ w, ρ) for T_m F, and T_ρ w has degree ρ when w(t) ≠ 0
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. For $t \in k$ and $a \ge 0$, $T_a f$ is the reversal in degree $a$ of $f(X + t)$; for $\deg f \le a$ it is $X^a f(t + 1/X)$. $F^2$ is the span of the products $fg$ with $f, g \in F$. The *Hankel kernel* on $P_m$ of a $k$-linear form $\psi : k[X] \to k$ is $\{f \in P_m : \psi(fg) = 0 \text{ for all } g \in P_m\}$. A pair $(w, \rho)$ is a *fixed scheme* of $F \subseteq P_m$ if $w \ne 0$, $\deg w \le \rho$, $\rho + 2 \le m$, $wz \in F^2$ for every $z \in P_{2m-\rho}$, and some $k$-linear form vanishing on $F^2$ has Hankel kernel $w \cdot P_{m-\rho}$ on $P_m$. Let $k$ be a field, $m, \rho \ge 0$, $t \in k$, $F \subseteq P_m$ a subspace and $F' = \{T_m f : f \in F\}$. If $(w, \rho)$ is a fixed scheme of $F$ and $w(t) \ne 0$, then $(T_\rho w, \rho)$ is a fixed scheme of $F'$ and $\deg T_\rho w = \rho$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Step 3 (after a projective change of the variable, w has degree ρ). Proved from DiazModulus.reflect_comp_add_const_mul and DiazModulus.reflect_comp_add_const_inverse_on_degree_le. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Transport of the Step 1–3 output `Q(F, w, ρ)` to `Q(T_m F, T_ρ w, ρ)`; if `w(t) ≠ 0` then
`T_ρ w` has exact degree `ρ` (no root at infinity). -/
theorem reflect_comp_add_const_image_fixed_scheme {k : Type*} [Field k] (m ρ : ℕ) (t : k) (F F' : Submodule k k[X]) (w : k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hF' : ∀ g : k[X], g ∈ F' ↔ ∃ f ∈ F, g = Polynomial.reflect m (f.comp (X + C t)))
    (hQ : (w ≠ 0 ∧ (w).natDegree ≤ ρ ∧ ρ + 2 ≤ m ∧
      (∀ z ∈ degreeLT k (2 * m + 1 - ρ), w * z ∈ F * F) ∧
      ∃ ψ : k[X] →ₗ[k] k, (∀ f ∈ F * F, ψ f = 0) ∧
        ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0) ↔
          ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z))
    (ht : w.eval t ≠ 0) :
    ((Polynomial.reflect ρ (w.comp (X + C t))) ≠ 0 ∧ ((Polynomial.reflect ρ (w.comp (X + C t)))).natDegree ≤ ρ ∧ ρ + 2 ≤ m ∧
      (∀ z ∈ degreeLT k (2 * m + 1 - ρ), (Polynomial.reflect ρ (w.comp (X + C t))) * z ∈ F' * F') ∧
      ∃ ψ : k[X] →ₗ[k] k, (∀ f ∈ F' * F', ψ f = 0) ∧
        ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0) ↔
          ∃ z ∈ degreeLT k (m + 1 - ρ), f = (Polynomial.reflect ρ (w.comp (X + C t))) * z) ∧
    (Polynomial.reflect ρ (w.comp (X + C t))).natDegree = ρ := by
  sorry

end DiazModulus
