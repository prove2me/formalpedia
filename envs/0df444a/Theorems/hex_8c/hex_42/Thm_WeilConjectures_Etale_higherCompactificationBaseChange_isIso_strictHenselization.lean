-- Prove2me | Theorems.hex_8c.hex_42.Thm_WeilConjectures_Etale_higherCompactificationBaseChange_isIso_strictHenselization
-- name    : WeilConjectures.Etale.higherCompactificationBaseChange_isIso_strictHenselization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:33:26.96929+00:00
-- url     : https://prove2.me/theorems/8c42f924-cb96-5b3c-a498-161e9d54cb36
-- title:
--   $R^qf_!$ commutes with base change to a strict henselization
-- statement:
--   Let $V$ be affine, $v$ a geometric point of $V$, $j:U\to P$ an open immersion, $p:P\to V$ proper and $P'=P\times_V\operatorname{Spec}\mathcal O^{sh}_{V,v}$ (along the canonical map). For every abelian sheaf $F$ on $U$ and $q$, the base change map $(R^qp_*j_!F)|_{\operatorname{Spec}\mathcal O^{sh}}\to R^qp'_*\big((j_!F)|_{P'}\big)$ is an isomorphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.5 (tag 03Q6), p. 76. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.6 (tag 03Q8): $R^pf_*F$ is the sheaf associated to $V\mapsto H^p(X\times_YV,F)$, p. 76. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d8.hex_9a.Def_WeilConjectures_Etale_HigherCompactificationBaseChange

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

theorem WeilConjectures.Etale.higherCompactificationBaseChange_isIso_strictHenselization
    {V : Scheme.{u}} [IsAffine V] {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀]
    (v : Spec (.of Ω₀) ⟶ V) {U P Pprime : Scheme.{u}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ V) [IsProper p] (gprime : Pprime ⟶ P) (pprime : Pprime ⟶ Spec (OSh v))
    (h : IsPullback gprime pprime p (tc v)) (q : ℕ) (F : SmallEtaleAbelianSheaf U) :
    IsIso (WeilConjectures.Etale.higherCompactificationBaseChange j p (tc v) gprime pprime h q F) := by sorry
