-- Prove2me | Theorems.hex_95.hex_73.Thm_WeilConjectures_Etale_isIso_higherDirectImageBaseChange_of_locallyProjective_of_closedPoint
-- name    : WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_locallyProjective_of_closedPoint
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:04.706825+00:00
-- url     : https://prove2.me/theorems/9573c090-5fbb-57eb-9827-dcb030ff0030
-- title:
--   Proper base change at a closed point for a locally projective morphism
-- statement:
--   Let $K$, $L$ be perfect fields, $\bar f:P\to S$ quasi-compact, quasi-separated and locally projective over $K$, $g:\operatorname{Spec}L\to S$ a closed immersion and $(g',f')$ the cartesian square. For every torsion sheaf $G$ on $P$ and $q\in\mathbb N$, the base change map $g^*R^q\bar f_*G\to R^qf'_*g'^*G$ is an isomorphism.
--   `higherDirectImageBaseChange h q G` is the base change map $g^*R^qf_*G\to R^qf'_*g'^*G$ for a cartesian square $h$.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter I, Theorem 6.1 and remark 6.1′, pp. 61–63. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_locallyProjective_of_closedPoint
    (K L : Type) [fieldK : Field K] [perfectK : PerfectField K] [fieldL : Field L]
    [perfectL : PerfectField L]
    {S P P' : Scheme.{0}} (fbar : P ⟶ S) [qcF : QuasiCompact fbar] [qsF : QuasiSeparated fbar]
    (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective K fbar)
    (g : Spec (.of L) ⟶ S) [closedG : IsClosedImmersion g]
    {f' : P' ⟶ Spec (.of L)} {g' : P' ⟶ P} (h : IsPullback g' f' fbar g)
    (G : SmallEtaleAbelianSheaf P) (hG : HenselPair.IsTorsionSheaf G) (q : ℕ) :
    IsIso (higherDirectImageBaseChange h q G) := by sorry
