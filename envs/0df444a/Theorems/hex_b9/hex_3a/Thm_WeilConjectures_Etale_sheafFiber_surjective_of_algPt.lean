-- Prove2me | Theorems.hex_b9.hex_3a.Thm_WeilConjectures_Etale_sheafFiber_surjective_of_algPt
-- name    : WeilConjectures.Etale.sheafFiber_surjective_of_algPt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:06:29.380259+00:00
-- url     : https://prove2.me/theorems/b93ac6eb-131b-5a81-9edd-c0f100c6ceb4
-- title:
--   Surjectivity on stalks can be checked at the algebraic closure of the residue field
-- statement:
--   Let $m:F\to G$ be a morphism of abelian sheaves on $T_{\mathrm{et}}$ and $x:\operatorname{Spec}\Omega\to T$ a geometric point with image $t$. If $m$ is surjective on stalks at $\operatorname{Spec}\overline{\kappa(t)}\to T$, it is surjective on stalks at $x$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remark 29.8 (tag 04FN): a morphism of geometric points induces an isomorphism of stalks, p. 36–37. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.sheafFiber_surjective_of_algPt {T : Scheme.{0}}
    {F G : SmallEtaleAbelianSheaf T} (m : F ⟶ G) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ T)
    (h : Function.Surjective ((Scheme.pointSmallEtale (algPt T (x default))).sheafFiber.map m)) :
    Function.Surjective ((Scheme.pointSmallEtale x).sheafFiber.map m) := by sorry
