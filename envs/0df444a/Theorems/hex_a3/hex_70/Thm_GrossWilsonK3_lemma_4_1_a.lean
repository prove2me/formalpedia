-- Prove2me | Theorems.hex_a3.hex_70.Thm_GrossWilsonK3_lemma_4_1_a
-- name    : GrossWilsonK3.lemma_4_1_a
-- status  : Open
-- author  : @sideart314
-- created : 2026-11-29T15:15:34.935745+00:00
-- url     : https://prove2.me/theorems/a37037dc-57ee-5c32-a6c8-77f29abf1ceb
-- title:
--   Lemma 4.1: when a closed $(1,1)$-form near an $I_1$ fibre is $i\partial\bar\partial$-exact
-- statement:
--   Let $U$ be a contractible neighbourhood of a point of the discriminant locus, with holomorphic coordinate $y$ vanishing there and $U\cap\Delta=\{0\}$. Let $U^*=U\setminus\{0\}$ and $X_{U^*}=f^{-1}(U^*)$, with periods $\tau_1,\tau_2$ and frame $\vartheta_v,\vartheta_h$ as in §4. Let $\omega$ be a real closed $(1,1)$-form on $X_{U^*}$,
--   $$\omega=\frac{i}{2}\big(\alpha\,\vartheta_v\wedge\bar\vartheta_v+\beta\,\vartheta_h\wedge\bar\vartheta_v+\bar\beta\,\vartheta_v\wedge\bar\vartheta_h+\gamma\,\vartheta_h\wedge\bar\vartheta_h\big).$$
--   There exists a function $\varphi$ on $X_{U^*}$ with $\omega=i\partial\bar\partial\varphi$ if and only if $\omega$ represents the zero cohomology class on $X_{U^*}$ and
--   $$\int_{X_b}\beta\,dx_1\wedge dx_2=0\qquad\text{for all } b\in U^*.$$
--
--   This $\partial\bar\partial$-lemma on the punctured neighbourhood of a singular fibre is what allows the Ooguri–Vafa metric to be glued to the semi-flat metric within the same Kähler class.
--
--   **Formalization Note** $X_{U^*}$ is modelled as $(U^*\times\mathbb{C})/\Lambda$. Functions and forms on $X_{U^*}$ are lattice-invariant ones on $U^*\times\mathbb{C}$. "Zero cohomology class" is encoded as $\omega=d\eta$ for a smooth real 1-form $\eta$ invariant under translations by local holomorphic lattice sections. $\varphi$ is taken real-valued and smooth.
-- source:
--   M. Gross and P.M.H. Wilson, Large complex structure limits of K3 surfaces, J. Differential Geom. 55 (2000), 475-546, arXiv:math/0008018 (v3, April 2001), https://arxiv.org/abs/math/0008018; §4, Lemma 4.1, first assertion (p. 35)

import Mathlib
import Definitions.hex_ea.hex_89.Def_GrossWilsonK3_CanonicalCoords

open scoped ContDiff

namespace GrossWilsonK3

theorem lemma_4_1_a (U : Set ℂ) (τ₁ τ₂ : ℂ → ℂ) (hU : IsI1PeriodData U τ₁ τ₂)
    (α γ : C2 → ℝ) (β : C2 → ℂ)
    (hα : ContDiffOn ℝ ∞ α (puncturedTube U)) (hβ : ContDiffOn ℝ ∞ β (puncturedTube U))
    (hγ : ContDiffOn ℝ ∞ γ (puncturedTube U))
    (hαp : IsLatticePeriodic U τ₁ τ₂ α) (hβp : IsLatticePeriodic U τ₁ τ₂ β)
    (hγp : IsLatticePeriodic U τ₁ τ₂ γ)
    (hclosed : IsClosed11 U (frameCoeff τ₁ τ₂ α γ β)) :
    (∃ φ : C2 → ℝ, ContDiffOn ℝ ∞ φ (puncturedTube U) ∧ IsLatticePeriodic U τ₁ τ₂ φ ∧
        IsDdbarOf U (frameCoeff τ₁ τ₂ α γ β) φ) ↔
      (IsExactOnQuotient U τ₁ τ₂ (frameCoeff τ₁ τ₂ α γ β) ∧
        ∀ y ∈ U \ {0}, fibreIntegralC τ₁ τ₂ β y = 0) := by
  sorry

end GrossWilsonK3
