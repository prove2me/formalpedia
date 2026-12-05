-- Prove2me | Theorems.hex_a1.hex_50.Thm_WeilConjectures_Etale_P1BaseChange_killsRestrictedTorsionClasses_P1
-- name    : WeilConjectures.Etale.P1BaseChange.killsRestrictedTorsionClasses_P1
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:26:27.899667+00:00
-- url     : https://prove2.me/theorems/a150483b-4879-54fa-9f08-34fcbb5c0742
-- title:
--   Torsion classes on the closed fibre of $\mathbb P^1$ are killed by torsion embeddings
-- statement:
--   Let $A$ be a ring and $I$ an ideal (universe $u$) satisfying the vanishing hypothesis (for every injective sheaf $J$ on $\mathbb P^1_A$, every $n\ne0$ and every $q$, $H^{q+1}(\mathbb P^1_{A/I},i^{*}J[n])=0$, where $J[n]$ is the $n$-torsion of $J$ and $i:\mathbb P^1_{A/I}\to\mathbb P^1_A$). Then the restricted killing property holds for $i:\mathbb P^1_{A/I}\to\mathbb P^1_A$: every class in $H^{q+1}(\mathbb P^1_{A/I},i^{*}F)$, $F$ torsion, is killed by $i^{*}$ of an injection $F\to F'$ of torsion sheaves.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_d6.Def_WeilConjectures_Etale_P1BaseChange

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.P1BaseChange
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale.HenselPair WeilConjectures.ProjLine
open WeilConjectures.Etale.ProperBaseChangeP1 WeilConjectures.Etale.LambdaInj
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable (A : Type u) [CommRing A] (I : Ideal A)
variable {A I}

theorem WeilConjectures.Etale.P1BaseChange.killsRestrictedTorsionClasses_P1 (hV : ClosedFibreVanishing A I) : GabberAffine.KillsRestrictedTorsionClasses (iP1 I) := by sorry
