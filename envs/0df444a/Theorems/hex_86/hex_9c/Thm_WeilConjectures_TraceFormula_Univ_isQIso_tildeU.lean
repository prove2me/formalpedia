-- Prove2me | Theorems.hex_86.hex_9c.Thm_WeilConjectures_TraceFormula_Univ_isQIso_tildeU
-- name    : WeilConjectures.TraceFormula.Univ.isQIso_tildeU
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T15:41:55.437435+00:00
-- url     : https://prove2.me/theorems/869c44c9-d2f6-57fa-9414-43b83ffa7280
-- title:
--   Base change of a quasi-isomorphism from a free model to a bounded complex of flat modules
-- statement:
--   Let $\sigma:R\to A$ be a surjective ring map and $c\in R$ with $\sigma(c)=0$. Let $u:C\to L_1$ be a quasi-isomorphism from a bounded complex of finite free $R$-modules to a bounded complex of flat $R$-modules, and $\rho:L_1\to L_0$ a $\sigma$-semilinear morphism of complexes, surjective in each degree with kernel in $c\,L_1$. Then the $A$-linear extension of $\rho\circ u$, from $C\otimes_\sigma A$ to $L_0$, is a quasi-isomorphism.
-- source:
--   The Stacks Project, More on Algebra, Lemma 15.60.7 (Tag 064K) and Lemma 15.60.12 (Tag 064L). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

set_option autoImplicit false
open Matrix TensorProduct
open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model
universe u u' v v' w w'

theorem WeilConjectures.TraceFormula.Univ.isQIso_tildeU {R A : Type} [CommRing R] [CommRing A] {σ : R →+* A} (hσ : Function.Surjective σ) {c : R} (hc : σ c = 0)
    {r : ℕ → ℕ} {C : MatCx R r} {M : ℕ} (hr : ∀ i, M < i → r i = 0)
    {L₁ : Cx.{0, w} R} [∀ i, Module.Flat R (L₁.X i)] (hL₁ : ∀ i, M < i → Subsingleton (L₁.X i))
    {L₀ : Cx.{0, w} A} {u : ∀ i, (Fin (r i) → R) →ₗ[R] L₁.X i} (hu : Cx.IsChain C.toCx L₁ u)
    (hq : Cx.IsQIso C.toCx L₁ u) {ρ : ∀ i, L₁.X i →ₛₗ[σ] L₀.X i} (hρ : Cx.IsChain L₁ L₀ ρ)
    (hs : ∀ i, Function.Surjective (ρ i)) (hk : ∀ i x, ρ i x = 0 → ∃ y, x = c • y) :
    Cx.IsQIso (C.map σ).toCx L₀ fun i ↦ tildeU σ (n := r i) ((ρ i).comp (u i)) := by sorry
