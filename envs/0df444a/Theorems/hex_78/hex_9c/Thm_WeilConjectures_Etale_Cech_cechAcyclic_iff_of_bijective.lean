-- Prove2me | Theorems.hex_78.hex_9c.Thm_WeilConjectures_Etale_Cech_cechAcyclic_iff_of_bijective
-- name    : WeilConjectures.Etale.Cech.cechAcyclic_iff_of_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:33:15.860806+00:00
-- url     : https://prove2.me/theorems/789c571b-8fc8-5eb0-bc7d-0bc4f88e4502
-- title:
--   Čech acyclicity is invariant under a map of presheaves bijective on the nerve
-- statement:
--   Let $\mathcal U$ be a family of maps to $U$ in a category with finite wide pullbacks and $\varphi:F\to F'$ a map of presheaves of abelian groups which is bijective on every finite fiber product $U_{\sigma_0}\times_U\dots\times_UU_{\sigma_n}$ of the family. Then $F$ is Čech acyclic for $\mathcal U$ if and only if $F'$ is.
-- source:
--   Auxiliary lemma of this formalization (standard Čech cohomology, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.Cech
open CategoryTheory CategoryTheory.Limits Opposite
set_option backward.isDefEq.respectTransparency.types false
universe w v v' u u'
variable {C : Type u} [Category.{v} C] [HasFiniteWidePullbacks C]
  {C' : Type u'} [Category.{v'} C'] [HasFiniteWidePullbacks C']
variable {U : C} (𝒰 : Family.{w} U) {F F' : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (φ : F ⟶ F')

theorem WeilConjectures.Etale.Cech.cechAcyclic_iff_of_bijective
    (hφ : ∀ {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι), Function.Bijective (φ.app (op (nerve 𝒰 σ)))) :
    CechAcyclic 𝒰 F ↔ CechAcyclic 𝒰 F' := by sorry
