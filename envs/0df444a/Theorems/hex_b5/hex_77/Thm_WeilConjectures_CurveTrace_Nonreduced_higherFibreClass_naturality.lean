-- Prove2me | Theorems.hex_b5.hex_77.Thm_WeilConjectures_CurveTrace_Nonreduced_higherFibreClass_naturality
-- name    : WeilConjectures.CurveTrace.Nonreduced.higherFibreClass_naturality
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:33:45.178457+00:00
-- url     : https://prove2.me/theorems/b577e8c9-4eaa-5ef1-8573-e08d803e99cd
-- title:
--   Naturality of the fibre class of higher direct images
-- statement:
--   Let $q:Z\to S$, $s$ a geometric point of $S$ (with algebraically closed field), $r\in\mathbb N$, $\varphi:F\to G$ a map of abelian étale sheaves on $Z$ and $z\in H^r(Z,F)$. Then the stalk at $s$ of $R^rq_*\varphi$ sends the fibre class of $z$ to the fibre class of $H^r(\varphi)z$.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter I, §6, p. 61. Naturality of the map from global cohomology to stalks of higher direct images. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.higherFibreClass_naturality {Z S : Scheme.{0}} (q : Z ⟶ S) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (r : ℕ) {F G : SmallEtaleAbelianSheaf Z} (φ : F ⟶ G) (z : F.H r) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((higherDirectImage q r).map φ)
        (higherFibreClass q s r F z) =
      higherFibreClass q s r G (Sheaf.H.map φ r z) := by sorry
