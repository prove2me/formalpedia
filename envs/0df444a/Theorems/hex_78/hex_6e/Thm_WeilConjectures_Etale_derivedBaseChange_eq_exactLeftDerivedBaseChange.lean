-- Prove2me | Theorems.hex_78.hex_6e.Thm_WeilConjectures_Etale_derivedBaseChange_eq_exactLeftDerivedBaseChange
-- name    : WeilConjectures.Etale.derivedBaseChange_eq_exactLeftDerivedBaseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:56:41.61019+00:00
-- url     : https://prove2.me/theorems/786e928d-c4f3-5610-8a99-3a8404684659
-- title:
--   The derived base change map for schemes is an instance of the abstract construction
-- statement:
--   For a commutative square $g'f=f'g$ of schemes, the derived base change map $g^*Rf_*\to Rf'_*g'^*$ (`derivedBaseChange`) equals the abstract map `exactLeftDerivedBaseChange` built from the adjunctions $g'^*\dashv g'_*$, $g^*\dashv g_*$ and the exchange of pushforwards.
--   Abstract setting: adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ with exact left adjoints, additive functors $P$, $P'$ with right derived functors on $D^+$, and an exchange isomorphism $\varepsilon:R_1P\cong P'R_2$; `exactLeftDerivedBaseChange adj₁ adj₂ ε` is the induced derived base change map $L_2^+\circ RP\to RP'\circ L_1^+$ (the mate of the derived exchange).
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 21.15.1 (tag 0736), p. 24 (base change map constructed on resolutions); SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 4.2.12, p. 203. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b3.hex_6e.Def_WeilConjectures_Etale_ExactLeftDerivedBaseChangeFacAppQuotientDefs

attribute [local instance] WeilConjectures.Etale.derivedBaseChangeComplex_preservesInjective

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory

open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.Homological
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}

theorem WeilConjectures.Etale.derivedBaseChange_eq_exactLeftDerivedBaseChange (w : g' ≫ f = f' ≫ g) :
    derivedBaseChange w =
      exactLeftDerivedBaseChange (smallEtalePullbackPushforwardAdjunction g')
        (smallEtalePullbackPushforwardAdjunction g) (smallEtalePushforwardExchange w) := by sorry
