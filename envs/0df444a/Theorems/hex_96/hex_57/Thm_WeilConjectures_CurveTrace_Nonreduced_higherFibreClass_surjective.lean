-- Prove2me | Theorems.hex_96.hex_57.Thm_WeilConjectures_CurveTrace_Nonreduced_higherFibreClass_surjective
-- name    : WeilConjectures.CurveTrace.Nonreduced.higherFibreClass_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:33:55.444158+00:00
-- url     : https://prove2.me/theorems/96571f0e-1f1a-5e0b-af12-9271f4fd0355
-- title:
--   Over an algebraically closed field, the fibre class of higher direct images is surjective
-- statement:
--   Let $K$ be algebraically closed, $q:Z\to\operatorname{Spec}K$, $r\in\mathbb N$ and $F$ an abelian étale sheaf on $Z$. The map $H^r(Z,F)\to(R^rq_*F)_{\bar s}$ to the stalk at the geometric point $\bar s=\operatorname{Spec}K$ (`higherFibreClass q (𝟙 _) r F`) is surjective.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.29.5 (tag 03PR), p. 35. Every étale neighbourhood of the geometric point of Spec K has a section. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.higherFibreClass_surjective {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
    (q : Z ⟶ Spec (.of K)) (r : ℕ) (F : SmallEtaleAbelianSheaf Z) :
    Function.Surjective (higherFibreClass q (𝟙 (Spec (.of K))) r F) := by sorry
