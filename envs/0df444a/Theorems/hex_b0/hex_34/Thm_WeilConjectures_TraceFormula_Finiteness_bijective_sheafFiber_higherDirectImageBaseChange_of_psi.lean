-- Prove2me | Theorems.hex_b0.hex_34.Thm_WeilConjectures_TraceFormula_Finiteness_bijective_sheafFiber_higherDirectImageBaseChange_of_psi
-- name    : WeilConjectures.TraceFormula.Finiteness.bijective_sheafFiber_higherDirectImageBaseChange_of_psi
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:09:05.744287+00:00
-- url     : https://prove2.me/theorems/b0340e73-f695-50a0-8be0-650cf44e5794
-- title:
--   Base change is bijective on stalks under universal homeomorphism
-- statement:
--   Here `psi g s'` is the morphism $\operatorname{Spec}\mathcal O^{sh}_{s'}\to\operatorname{Spec}\mathcal O^{sh}_{g\circ s'}$ of strict henselizations induced by $g:X'\to X$ at a geometric point $s'$, and `rho g s'` the ring map. Assume `PsiUnivHomeoHyp g` for $g:X'\to X$, and let $h$ be a pullback square of $f:Y\to X$ along $g$. For every separably closed geometric point $s'$ of $X'$, every $q$ and every sheaf $G$ on $Y$, the base change map $g^*R^qf_*G\to R^qf'_*(g'^*G)$ is bijective on the stalk at $s'$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of higher direct images along a proper morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_56.hex_fd.Def_WeilConjectures_TraceFormula_FinitenessRadicialHensel

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]
variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f']

theorem WeilConjectures.TraceFormula.Finiteness.bijective_sheafFiber_higherDirectImageBaseChange_of_psi
    (hH : PsiUnivHomeoHyp g) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s' : Spec (.of Ω) ⟶ X') (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    Function.Bijective ((Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange h q G)) := by sorry
