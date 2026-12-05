-- Prove2me | Theorems.hex_cb.hex_ce.Thm_WeilConjectures_Etale_B7_coverKills_of_integralLimitKill
-- name    : WeilConjectures.Etale.B7.coverKills_of_integralLimitKill
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:26:37.890848+00:00
-- url     : https://prove2.me/theorems/cbce36af-e9bd-5069-a0ca-30431b0720fe
-- title:
--   Killing classes on quotients of domains by finite covers
-- statement:
--   Assume the property `IntegralLimitKill`: for every domain $B$, ideal $J$, finite abelian group $M$ and class $\eta\in H^{n+1}(\operatorname{Spec}B/J,M)$, the pullback of $\eta$ to $\operatorname{Spec}(B/J\otimes_B\bar B)$ vanishes, where $\bar B$ is the integral closure of $B$ in an algebraic closure of its fraction field. Then for every domain $B$, ideal $J$, $n$ and finite $M$, `CoverKills B J (n+1) M` holds: every class in $H^{n+1}(\operatorname{Spec}B/J,M)$ is killed after a finite $B$-algebra $C$ that lifts all geometric points of $\operatorname{Spec}B$.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 1600000`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2f.hex_ed.Def_WeilConjectures_Etale_AbsoluteIntegralClosureKilling

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.B7
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
set_option maxHeartbeats 1600000

theorem WeilConjectures.Etale.B7.coverKills_of_integralLimitKill (hL : IntegralLimitKill.{u}) (B : Type u) [CommRing B]
    [IsDomain B] (J : Ideal B) (n : ℕ) (M : Ab.{u + 1}) [Finite (ToType M)] :
    CoverKills B J (n + 1) M := by sorry
