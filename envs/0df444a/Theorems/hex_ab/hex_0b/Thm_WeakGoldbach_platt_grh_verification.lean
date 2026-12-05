-- Prove2me | Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
-- name    : WeakGoldbach.platt_grh_verification
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T05:50:16.594187+00:00
-- url     : https://prove2.me/theorems/ab0b1612-fc4f-5672-90a7-ab66c69a6756
-- title:
--   Platt's numerical verification of GRH for the moduli and heights used in ternary Goldbach
-- statement:
--   ## Platt's numerical verification of GRH, at the heights needed for ternary Goldbach
--
--   Let $q\ge1$ be a modulus and $\chi$ a **primitive** Dirichlet character modulo $q$. If $q$ is **odd** and $q\le 3\cdot 10^{5}$, then every zero $\rho$ of $L(s,\chi)$ with $0<\operatorname{Re}\rho<1$ and $|\operatorname{Im}\rho|\le 10^{8}/q$ satisfies $\operatorname{Re}\rho=\tfrac12$. If $q$ is **even** and $q\le 4\cdot 10^{5}$, the same holds under the weaker height restriction $|\operatorname{Im}\rho|\le\max\left(10^{8}/q,\ 200+7.5\cdot 10^{7}/q\right)$.
--
--   This is D. Platt's computation, *Numerical computations concerning the GRH* (arXiv:1305.3087), Theorem 7.1 together with Theorem 3.2 (the zero count with $|\operatorname{Im}s|\le t_0$, $\operatorname{Re}s\in(0,1)$), quoted by Helfgott as [H, §9.6] and used there in Corollary 7.1.3, Theorem 7.1.4 and Proposition 7.1.5 — hence in (14.7), (14.27), and in the base gap of the minor arcs.
--
--   The statement is **finite**: it asserts a zero-free property only for finitely many moduli and finitely many heights, and it is the form in which the ternary Goldbach proof consumes GRH. It is not the generalized Riemann hypothesis itself, which asserts the same conclusion with no restriction on $q$ and no restriction on the height.
--
--   **Formalization Note** $\chi$ ranges over `DirichletCharacter ℂ q`; the zeros are those of Mathlib's meromorphic continuation `DirichletCharacter.LFunction`, and the range $0<\operatorname{Re}\rho<1$ together with primitivity means these are exactly the nontrivial zeros. Heights are measured by $|\operatorname{Im}\rho|$, so the symmetry $\rho\mapsto\bar\rho$ is built into the statement rather than assumed.
-- source:
--   D. Platt, arXiv:1305.3087, Theorem 7.1 and Theorem 3.2 (zero counts with |Im s| <= t_0, Re s in (0,1)); quoted in Helfgott, arXiv:1501.05438, section 9.6, and used in Corollary 7.1.3, Theorem 7.1.4, Proposition 7.1.5. The statement is the hypothesis `TernaryGoldbach.PlattGRH` of the formalization calr3/ternary-goldbach (TernaryGoldbach/Statement.lean), restated in the platform's notation.

import Mathlib
open scoped DirichletCharacter

namespace WeakGoldbach

theorem platt_grh_verification :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      (Odd q → q ≤ 300000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        |ρ.im| ≤ 1e8 / (q : ℝ) → ρ.re = 1 / 2) ∧
      (Even q → q ≤ 400000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        |ρ.im| ≤ max (1e8 / (q : ℝ)) (200 + 7.5e7 / (q : ℝ)) → ρ.re = 1 / 2) := by sorry

end WeakGoldbach
