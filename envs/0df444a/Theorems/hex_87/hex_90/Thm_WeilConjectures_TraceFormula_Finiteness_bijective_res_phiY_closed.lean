-- Prove2me | Theorems.hex_87.hex_90.Thm_WeilConjectures_TraceFormula_Finiteness_bijective_res_phiY_closed
-- name    : WeilConjectures.TraceFormula.Finiteness.bijective_res_phiY_closed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:45:30.175611+00:00
-- url     : https://prove2.me/theorems/87903ec2-c041-579d-a0b9-cb8dc71567dd
-- title:
--   Restriction to the closed fibre along a closed subscheme
-- statement:
--   Let $K$ be perfect, $A$ of finite type over $K$, $A\to A'$ surjective and $s'$ a separably closed geometric point of $\operatorname{Spec}A'$. For a torsion sheaf $G$ on $\mathbb P^1_A$, the restriction map in degree $q$ along the comparison of closed fibres over the strict henselizations at $s'$ and at its image is bijective.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_44.hex_01.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedRes

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] ULift.algebra'
set_option maxHeartbeats 1600000

theorem WeilConjectures.TraceFormula.Finiteness.bijective_res_phiY_closed (K : Type) [Field K] [PerfectField K] {A A' : Type} [CommRing A]
    [CommRing A'] [Algebra A A'] [Algebra K A] [Algebra.FiniteType K A]
    (hA : Function.Surjective (algebraMap A A')) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s' : Spec (.of Ω) ⟶ Spec (.of A')) (q : ℕ) (G : SmallEtaleAbelianSheaf (P1 A))
    (hG : HenselPair.IsTorsionSheaf G) :
    Function.Bijective (GabberAffine.res (phiY (P1.isPullback_bcMap A A') s')
      ((smallEtalePullback (psh (s' ≫ gA A A') (P1.π A))).obj G) q) := by sorry
