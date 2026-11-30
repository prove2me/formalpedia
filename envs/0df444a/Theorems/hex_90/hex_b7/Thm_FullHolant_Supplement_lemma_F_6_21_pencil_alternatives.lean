-- Prove2me | Theorems.hex_90.hex_b7.Thm_FullHolant_Supplement_lemma_F_6_21_pencil_alternatives
-- name    : FullHolant.Supplement.lemma_F_6_21_pencil_alternatives
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:31.860874+00:00
-- url     : https://prove2.me/theorems/90b71cf0-7f6b-5103-89bf-876dc0d11a07
-- title:
--   Proposition F.6.21 (proof) — contraction pencils $q_s=A-sB$: a zero member, three-phase dependence, and the projectively-constant dichotomy
-- statement:
--   Let $Y$ be a set and $A,B:Y\to\mathbb C$. For $s\in\mathbb C$ consider the pencil member
--   $$q_s=A-sB.$$
--
--   1. **A zero member.** If $q_{s_0}=0$ for some $s_0$, then every member is a multiple of $B$:
--   $$q_s=(s_0-s)\,B\qquad(s\in\mathbb C).$$
--   2. **Three-phase dependence.** For pairwise distinct $s_1,s_2,s_3$, the coefficients $s_2-s_3$, $s_3-s_1$, $s_1-s_2$ are all nonzero, and
--   $$(s_2-s_3)\,q_{s_1}+(s_3-s_1)\,q_{s_2}+(s_1-s_2)\,q_{s_3}=0.$$
--   3. **Dichotomy.** Either the pencil is projectively constant, that is, there is a fixed $v:Y\to\mathbb C$ with every $q_s$ a scalar multiple of $v$, or for all distinct $s\ne t$ the member $q_s$ is nonzero and is not a scalar multiple of $q_t$.
--
--   In the proof of Proposition F.6.21 these facts are applied to the contraction pencils $q_s=\partial^{K_+(s)}_{ij}\tilde f$ of Equation (F.26). Item 1 settles pencils with a zero member. Items 2 and 3 show that three distinct phases of a pencil that is not projectively constant give three pairwise nonproportional members satisfying a linear dependence with all coefficients nonzero, which is the hypothesis of Lemma F.6.20.
--
--   **Formalization Note.** Functions $Y\to\mathbb C$ stand for tensors, with pointwise operations. "$q_s$ is not a multiple of $q_t$" is stated as: for every $c\in\mathbb C$ there is $y$ with $q_s(y)\ne c\,q_t(y)$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Proposition F.6.21 ('Write a pencil as q_s = A − sB. A zero member makes all other members proportional, which settles that case. If the pencil is not projectively constant, any three distinct phases give a linear dependence with all three coefficients nonzero, so Lemma F.6.20 applies to these members of B_N'), p.F-44 (PDF p.62); contraction pencils, Equation (F.26), p.F-47 (PDF p.65).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_21_pencil_alternatives {Y : Type} (A B : Y → ℂ) :
    (∀ s₀ : ℂ, (∀ y, A y - s₀ * B y = 0) → ∀ s y, A y - s * B y = (s₀ - s) * B y) ∧
    (∀ s₁ s₂ s₃ : ℂ, s₁ ≠ s₂ → s₂ ≠ s₃ → s₁ ≠ s₃ →
      (s₂ - s₃ ≠ 0 ∧ s₃ - s₁ ≠ 0 ∧ s₁ - s₂ ≠ 0) ∧
      ∀ y, (s₂ - s₃) * (A y - s₁ * B y) + (s₃ - s₁) * (A y - s₂ * B y) +
        (s₁ - s₂) * (A y - s₃ * B y) = 0) ∧
    ((∃ v : Y → ℂ, ∀ s : ℂ, ∃ c : ℂ, ∀ y, A y - s * B y = c * v y) ∨
      (∀ s t : ℂ, s ≠ t → (∃ y, A y - s * B y ≠ 0) ∧
        ∀ c : ℂ, ∃ y, A y - s * B y ≠ c * (A y - t * B y))) := by sorry

end FullHolant.Supplement
