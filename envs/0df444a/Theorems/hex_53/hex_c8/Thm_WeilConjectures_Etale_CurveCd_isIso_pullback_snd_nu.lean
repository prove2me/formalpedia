-- Prove2me | Theorems.hex_53.hex_c8.Thm_WeilConjectures_Etale_CurveCd_isIso_pullback_snd_nu
-- name    : WeilConjectures.Etale.CurveCd.isIso_pullback_snd_nu
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:16:51.881158+00:00
-- url     : https://prove2.me/theorems/53c8c860-4117-5b27-978c-26ad6f22963c
-- title:
--   The normalization of the smooth locus is an isomorphism above the smooth locus
-- statement:
--   Let $K$ be algebraically closed, $c:Z\to\operatorname{Spec}K$ proper and $\nu:\widetilde Z\to Z$ the normalization of $Z$ in its smooth locus. For every open immersion $j:W\to Z$ whose image lies in the smooth locus of $c$, the projection $\widetilde Z\times_ZW\to W$ is an isomorphism.
-- source:
--   Standard fact (normalization is an isomorphism over the normal locus); auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ca.hex_8f.Def_WeilConjectures_Etale_CurveCdReduced

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.CurveCd
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]
variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]

theorem WeilConjectures.Etale.CurveCd.isIso_pullback_snd_nu {W : Scheme.{0}} (j : W ⟶ Z) [IsOpenImmersion j]
    (hj : Set.range j.base ⊆ (c.smoothLocus : Set Z)) : IsIso (pullback.snd (nu c) j) := by sorry
