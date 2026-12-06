-- Prove2me | Theorems.hex_84.hex_4a.Thm_WeilConjectures_TraceFormula_Model_Cx_lift_step_succ
-- name    : WeilConjectures.TraceFormula.Model.Cx.lift_step_succ
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:48:00.436297+00:00
-- url     : https://prove2.me/theorems/844af4ba-1c29-559d-b949-b7ff64554c4b
-- title:
--   One degree of lifting through a quasi-isomorphism from a projective module
-- statement:
--   Let $u:D\to L$ be a quasi-isomorphism of complexes of $R$-modules, $M$ projective and $G_1:M\to D_{i+2}$, $G_2:M\to L_{i+1}$ with $dG_1=0$ and $uG_1=dG_2$. There are $h_1:M\to D_{i+1}$, $h_2:M\to L_i$ with $dh_1=G_1$ and $uh_1+dh_2=G_2$. Here `Cx R` is the concrete model of chain complexes of $R$-modules indexed by $\mathbb N$ used for trace formulas, `IsChain` says a family of linear maps is a chain map, `IsQIso` that it is a quasi-isomorphism and `Htp` that two chain maps are homotopic.
-- source:
--   Auxiliary lemma of this formalization (homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Model
open Cx
universe u v v' v''
variable {R : Type u} [CommRing R] {P : Cx.{u, v} R} {D : Cx.{u, v'} R} {L : Cx.{u, v''} R}
  {u : ∀ i, D.X i →ₗ[R] L.X i}

theorem WeilConjectures.TraceFormula.Model.Cx.lift_step_succ (hu : IsChain D L u) (hq : IsQIso D L u) (i : ℕ) {M : Type v}
    [AddCommGroup M] [Module R M] [Module.Projective R M] (G₁ : M →ₗ[R] D.X (i + 2))
    (G₂ : M →ₗ[R] L.X (i + 1)) (hG₁ : ∀ y, D.d (i + 2) (G₁ y) = 0)
    (hG₂ : ∀ y, u (i + 2) (G₁ y) = L.d (i + 1) (G₂ y)) :
    ∃ (h₁ : M →ₗ[R] D.X (i + 1)) (h₂ : M →ₗ[R] L.X i),
      ∀ y, D.d (i + 1) (h₁ y) = G₁ y ∧ u (i + 1) (h₁ y) + L.d i (h₂ y) = G₂ y := by sorry
