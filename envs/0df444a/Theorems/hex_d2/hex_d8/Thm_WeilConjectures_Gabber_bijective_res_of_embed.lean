-- Prove2me | Theorems.hex_d2.hex_d8.Thm_WeilConjectures_Gabber_bijective_res_of_embed
-- name    : WeilConjectures.Gabber.bijective_res_of_embed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:11.666045+00:00
-- url     : https://prove2.me/theorems/d2d8dd96-5ad3-5428-9f8e-70a7403c17ac
-- title:
--   Dimension shifting for restriction maps
-- statement:
--   Let $T$ be a class of objects stable under cokernels of monomorphisms, such that every object of $T$ embeds into an object of $T$ on which the restriction maps $\mathrm{res}(G,q)$ are bijective for all $q$. Then $\mathrm{res}(F,q)$ is bijective for all $F$ in $T$ and all $q$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_ad.Def_WeilConjectures_Etale_GabberInduction

open WeilConjectures
open WeilConjectures.Gabber
open CategoryTheory CategoryTheory.Limits Abelian
universe w w' u u' v v'
variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜]
  {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ] [HasExt.{w'} ℬ]
  (R : 𝒜 ⥤ ℬ) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  {O : 𝒜} {O' : ℬ} (τ : O' ⟶ R.obj O)
variable (T : 𝒜 → Prop)

theorem WeilConjectures.Gabber.bijective_res_of_embed
    (hQ : ∀ {F F' : 𝒜} (m : F ⟶ F'), Mono m → T F → T F' → T (cokernel m))
    (hE : ∀ F, T F → ∃ (G : 𝒜) (m : F ⟶ G), Mono m ∧ T G ∧
      ∀ q, Function.Bijective (res R τ G q)) :
    ∀ (q : ℕ) (F : 𝒜), T F → Function.Bijective (res R τ F q) := by sorry
