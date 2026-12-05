-- Prove2me | Theorems.hex_b0.hex_56.Thm_WeilConjectures_Etale_isIso_higherDirectImageBaseChange_of_projective_of_isClosedImmersion
-- name    : WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_projective_of_isClosedImmersion
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T23:09:47.316647+00:00
-- url     : https://prove2.me/theorems/b0562152-386f-5b91-a406-2a2063cc1623
-- title:
--   Proper base change along a closed immersion for projective morphisms over affine bases
-- statement:
--   Let $K$, $L$ be perfect, $A$, $B$ finitely generated over $K$, $L$, $f:Y\to\operatorname{Spec}A$ and $f':Y'\to\operatorname{Spec}B$ closed in $\mathbb P^N_A$, $\mathbb P^{N'}_B$, and $g:\operatorname{Spec}B\to\operatorname{Spec}A$ a closed immersion with a cartesian square $h$. For every torsion sheaf $G$ on $Y$ and $q$, the base change map is an isomorphism.
--   `higherDirectImageBaseChange h q G` is the base change map $g^*R^qf_*G\to R^qf'_*g'^*G$ for a cartesian square $h$.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter I, Theorem 6.1 and remark 6.1′, pp. 61–63. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_projective_of_isClosedImmersion
    (K L : Type) [fieldK : Field K] [perfectK : PerfectField K] [fieldL : Field L]
    [perfectL : PerfectField L]
    {A B : Type} [ringA : CommRing A] [ringB : CommRing B] [algKA : Algebra K A]
    [algLB : Algebra L B] [finTypeA : Algebra.FiniteType K A] [finTypeB : Algebra.FiniteType L B]
    {Y Y' : Scheme.{0}} (f : Y ⟶ Spec (.of A)) (f' : Y' ⟶ Spec (.of B))
    [qcF : QuasiCompact f] [qsF : QuasiSeparated f] [qcF' : QuasiCompact f']
    [qsF' : QuasiSeparated f']
    {g : Spec (.of B) ⟶ Spec (.of A)} [closedG : IsClosedImmersion g] {g' : Y' ⟶ Y}
    (h : IsPullback g' f' f g)
    (N : ℕ) (j : Y ⟶ PS A N) [closedJ : IsClosedImmersion j] (hj : j ≫ ProjSpace.π A N = f)
    (N' : ℕ) (j' : Y' ⟶ PS B N') [closedJ' : IsClosedImmersion j']
    (hj' : j' ≫ ProjSpace.π B N' = f')
    (G : SmallEtaleAbelianSheaf Y) (hG : HenselPair.IsTorsionSheaf G) (q : ℕ) :
    IsIso (higherDirectImageBaseChange h q G) := by sorry
