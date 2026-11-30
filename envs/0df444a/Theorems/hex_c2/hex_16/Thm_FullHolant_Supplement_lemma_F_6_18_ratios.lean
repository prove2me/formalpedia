-- Prove2me | Theorems.hex_c2.hex_16.Thm_FullHolant_Supplement_lemma_F_6_18_ratios
-- name    : FullHolant.Supplement.lemma_F_6_18_ratios
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:35:17.321657+00:00
-- url     : https://prove2.me/theorems/c216a456-8b55-5b64-854b-3fa85c2cc176
-- title:
--   Proposition F.6.18 (ratio facts) — $\mu_N \cap -\mu_N = \emptyset$ for odd $N$, and the two-pair array (F.24)
-- statement:
--   Let $N$ be odd and $\mu_N = \{z \in \mathbb C : z^N = 1\}$.
--
--   1. **Disjoint cosets.** $\mu_N \cap (-\mu_N) = \emptyset$: if $z^N = 1$ then $(-z)^N \ne 1$.
--   2. **No three pairwise ratios in $-\mu_N$.** For nonzero $a, b, c$, the three ratios $a/b$, $b/c$, $a/c$ cannot all lie in $-\mu_N$, because $a/c = (a/b)(b/c)$ would then lie in $\mu_N$.
--   3. **The two-pair array (F.24).** For $\delta, \gamma \in \mu_N$ and any $\rho$, the coefficients $\rho(1, \delta, -\gamma, -\delta\gamma^{-1})$ have block ratios $-\gamma, -\delta\gamma^{-1} \in -\mu_N$ with product
--   $$(-\gamma)(-\delta\gamma^{-1}) = \delta,$$
--   and satisfy the rank-one relation
--   $$\tilde q_x\,\tilde q_{\bar x} = \rho\cdot\rho\delta = (-\rho\gamma)(-\rho\delta\gamma^{-1}) = \tilde q_y\,\tilde q_{\bar y}.$$
--
--   In the dihedral quaternary classification, items 1–2 show that at most two complementary pairs of Walsh coefficients are nonzero. Item 3 places the two-pair case in $P_N([4])$ and shows it is a product of two nonsingular weighted equality or disequality binaries.
--
--   **Formalization Note.** Membership $r \in -\mu_N$ is written $(-r)^N = 1$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Proposition F.6.18 ('The cosets are disjoint for odd N. With zero endpoints, three nonzero central coefficient pairs would require three pairwise ratios in −µN, although the product of two lies in µN ... The two-pair case forms a 2+2 partition coset with ratios −γ, −δγ⁻¹ ∈ −µN, whose product is δ ... Equation (F.24) gives q̃_x q̃_x̄ = q̃_y q̃_ȳ'), pp.F-41–F-42 (PDF pp.59–60).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_18_ratios
    (N : ℕ) (hN : Odd N) :
    (∀ z : ℂ, z ^ N = 1 → (-z) ^ N ≠ 1) ∧
    (∀ a b c : ℂ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      ¬ ((-(a / b)) ^ N = 1 ∧ (-(b / c)) ^ N = 1 ∧ (-(a / c)) ^ N = 1)) ∧
    (∀ ρ δ γ : ℂ, γ ≠ 0 → δ ^ N = 1 → γ ^ N = 1 →
      (-(-γ)) ^ N = 1 ∧ (-(-δ * γ⁻¹)) ^ N = 1 ∧ (-γ) * (-δ * γ⁻¹) = δ ∧
      ρ * (ρ * δ) = (ρ * -γ) * (ρ * (-δ * γ⁻¹))) := by sorry

end FullHolant.Supplement
