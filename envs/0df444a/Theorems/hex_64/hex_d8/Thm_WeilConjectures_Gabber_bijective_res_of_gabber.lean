-- Prove2me | Theorems.hex_64.hex_d8.Thm_WeilConjectures_Gabber_bijective_res_of_gabber
-- name    : WeilConjectures.Gabber.bijective_res_of_gabber
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:33:11.991641+00:00
-- url     : https://prove2.me/theorems/64d84f19-5ad7-5fbc-b582-04ff61dea366
-- title:
--   Dévissage criterion for bijectivity of maps of Ext groups
-- statement:
--   Let $R:\mathcal A\to\mathcal B$ be an exact additive functor between abelian categories with Ext groups, $\tau:O'\to R(O)$, and $T$ a class of objects of $\mathcal A$ stable under cokernels of monomorphisms between its members. Let $\mathrm{res}^q_F:\operatorname{Ext}^q(O,F)\to\operatorname{Ext}^q(O',R(F))$ be the map given by $R$ and $\tau$ (`res`). Assume $\mathrm{res}^0_F$ is bijective for $F\in T$, and that every class in $\operatorname{Ext}^{q+1}(O,F)$, resp. $\operatorname{Ext}^{q+1}(O',R(F))$, with $F\in T$ is killed by some monomorphism $F\hookrightarrow F'$ with $F'\in T$ (resp. its image under $R$). Then $\mathrm{res}^q_F$ is bijective for all $q$ and all $F\in T$ (induction on $q$ by the long exact sequences).
-- source:
--   Auxiliary lemma of this formalization (standard homological algebra (dévissage by induction on the degree), no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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

theorem WeilConjectures.Gabber.bijective_res_of_gabber
    (hQ : ∀ {F F' : 𝒜} (m : F ⟶ F'), Mono m → T F → T F' → T (cokernel m))
    (h0 : ∀ F, T F → Function.Bijective (res R τ F 0))
    (hX : ∀ (q : ℕ) (F : 𝒜), T F → ∀ ξ : Ext O F (q + 1),
      ∃ (F' : 𝒜) (m : F ⟶ F'), Mono m ∧ T F' ∧ ξ.comp (Ext.mk₀ m) (add_zero _) = 0)
    (hZ : ∀ (q : ℕ) (F : 𝒜), T F → ∀ ξ : Ext O' (R.obj F) (q + 1),
      ∃ (F' : 𝒜) (m : F ⟶ F'), Mono m ∧ T F' ∧ ξ.comp (Ext.mk₀ (R.map m)) (add_zero _) = 0)
    (q : ℕ) (F : 𝒜) (hF : T F) : Function.Bijective (res R τ F q) := by sorry
