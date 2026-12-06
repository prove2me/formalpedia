-- Prove2me | Theorems.hex_80.hex_3f.Thm_WeilConjectures_TraceFormula_Univ_bcMapU_bijective
-- name    : WeilConjectures.TraceFormula.Univ.bcMapU_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T15:41:54.583127+00:00
-- url     : https://prove2.me/theorems/803fe8ea-9cf3-58d5-a07e-ae027e7032ea
-- title:
--   Base change identification A tensor M with N, in arbitrary universes
-- statement:
--   Let $\sigma:R\to A$ be a surjective ring map and $c\in R$ with $\sigma(c)=0$. Let $g:M\to N$ be a $\sigma$-semilinear surjection whose kernel is contained in $cM$. Then the induced $A$-linear map $A\otimes_R M\to N$ is bijective.
-- source:
--   Elementary (base change along a surjective ring map with principal kernel); no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase

set_option autoImplicit false
open Matrix TensorProduct
universe u u' v v' w w'

theorem WeilConjectures.TraceFormula.Univ.bcMapU_bijective {R : Type u} {A : Type u'} [CommRing R] [CommRing A] {σ : R →+* A} {M : Type v} {N : Type v'} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module A N] (hσ : Function.Surjective σ) {c : R} (hc : σ c = 0)
    (g : M →ₛₗ[σ] N) (hs : Function.Surjective g) (hk : ∀ x, g x = 0 → ∃ y, x = c • y) :
    Function.Bijective (bcMapU σ g) := by sorry
