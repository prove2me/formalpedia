-- Prove2me | Theorems.hex_53.hex_83.Thm_WeilConjectures_Etale_B7_integralLimitKill
-- name    : WeilConjectures.Etale.B7.integralLimitKill
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:26:38.011877+00:00
-- url     : https://prove2.me/theorems/5383ae68-c208-51cf-b341-54332d543032
-- title:
--   Classes on $\operatorname{Spec}B/J$ die on the absolute integral closure
-- statement:
--   For every domain $B$ (universe $u$), ideal $J$, finite abelian group $M$ and class $\eta\in H^{n+1}((\operatorname{Spec}B/J)_{ét},\underline M)$, the pullback of $\eta$ to $\operatorname{Spec}(B/J\otimes_B\bar B)$ vanishes, where $\bar B$ is the integral closure of $B$ in an algebraic closure of its fraction field (the property `IntegralLimitKill`).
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

theorem WeilConjectures.Etale.B7.integralLimitKill : IntegralLimitKill.{u} := by sorry
