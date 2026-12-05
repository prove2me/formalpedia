-- Prove2me | Theorems.hex_99.hex_af.Thm_WeilConjectures_Etale_isIso_higherDirectImageBaseChange_of_isIso_psi
-- name    : WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_isIso_psi
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:58.600768+00:00
-- url     : https://prove2.me/theorems/99afe9b6-669e-59a9-bf38-ebf59bbd77e8
-- title:
--   A base change criterion through strict henselizations
-- statement:
--   Let $Y'=Y\times_XX'$ (cartesian square with $f:Y\to X$, $g:X'\to X$, $f':Y'\to X'$), $f$ and $f'$ quasi-compact and quasi-separated. If for every geometric point $s'$ of $X'$ the induced map $\operatorname{Spec}\mathcal O^{sh}_{X',s'}\to\operatorname{Spec}\mathcal O^{sh}_{X,g(s')}$ is an isomorphism, then the base change maps $g^*R^qf_*G\to R^qf'_*(G|_{Y'})$ are isomorphisms for all $q$ and all abelian sheaves $G$ on $Y$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.5 (tag 03Q6), p. 76. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.6 (tag 03Q8): $R^pf_*F$ is the sheaf associated to $V\mapsto H^p(X\times_YV,F)$, p. 76. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
universe u

theorem WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_isIso_psi
    {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
    (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
    [QuasiSeparated f']
    (hψ : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X'), IsIso (WeilConjectures.Etale.ShStalk.psi g s'))
    (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    IsIso (higherDirectImageBaseChange h q G) := by sorry
