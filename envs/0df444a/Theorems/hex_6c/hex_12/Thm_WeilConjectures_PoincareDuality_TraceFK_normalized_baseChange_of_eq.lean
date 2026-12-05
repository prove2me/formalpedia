-- Prove2me | Theorems.hex_6c.hex_12.Thm_WeilConjectures_PoincareDuality_TraceFK_normalized_baseChange_of_eq
-- name    : WeilConjectures.PoincareDuality.TraceFK.normalized_baseChange_of_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:08:47.353065+00:00
-- url     : https://prove2.me/theorems/6c12df6a-2086-5b8b-9e6f-7cd47d5e5822
-- title:
--   A diagram chase: trace of the output, then gluing of the input
-- statement:
--   Let $V:\mathcal C\to\mathcal D$ be a functor, $x:X_0\to X_1$, $\tau:X_1\to X_2$, and morphisms in $\mathcal D$ with $V(\tau)c_0=\beta_1m_1m_2\tau'$ and $V(x)\beta_1'm_1m_2=\beta_0'n_1n_2$, where $\beta_1'=\beta_1$ and $\beta_0'=\beta_0$. Then $V(x\tau)c_0=\beta_0n_1n_2\tau'$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The quasi-finite trace on constants commutes with base change”, which follows Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Lemma 1.1, p. 135 (PDF p. 151): the trace mapping f_*f^*F → F of a quasi-finite flat morphism, Σ n(β)·s_β on stalks. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {C D : Type*} [Category C] [Category D]

theorem WeilConjectures.PoincareDuality.TraceFK.normalized_baseChange_of_eq (V : C ⥤ D) {X₀ X₁ X₂ : C} (x : X₀ ⟶ X₁) (τ : X₁ ⟶ X₂)
    {T W₀ W₀' W₁ W₁' W₂ : D} (c₀ : V.obj X₂ ⟶ T)
    (β₁ β₁' : V.obj X₁ ⟶ W₁) (m₁ : W₁ ⟶ W₁') (m₂ : W₁' ⟶ W₂) (τ' : W₂ ⟶ T)
    (β₀ β₀' : V.obj X₀ ⟶ W₀) (n₁ : W₀ ⟶ W₀') (n₂ : W₀' ⟶ W₂)
    (h_out : V.map τ ≫ c₀ = β₁ ≫ m₁ ≫ m₂ ≫ τ')
    (h_in : V.map x ≫ β₁' ≫ m₁ ≫ m₂ = β₀' ≫ n₁ ≫ n₂)
    (hβ₁ : β₁' = β₁) (hβ₀ : β₀' = β₀) :
    V.map (x ≫ τ) ≫ c₀ = β₀ ≫ n₁ ≫ n₂ ≫ τ' := by sorry
