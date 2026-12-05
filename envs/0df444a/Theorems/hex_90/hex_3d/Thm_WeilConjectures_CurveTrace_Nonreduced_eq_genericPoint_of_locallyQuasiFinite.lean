-- Prove2me | Theorems.hex_90.hex_3d.Thm_WeilConjectures_CurveTrace_Nonreduced_eq_genericPoint_of_locallyQuasiFinite
-- name    : WeilConjectures.CurveTrace.Nonreduced.eq_genericPoint_of_locallyQuasiFinite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:04.081604+00:00
-- url     : https://prove2.me/theorems/903dcadc-9a8b-547a-a3fb-469a800a7235
-- title:
--   For a locally quasi-finite map from an irreducible scheme, the generic point is alone in its fibre
-- statement:
--   Let $f:X\to Y$ be locally quasi-finite with $X$ irreducible. If $x\in X$ satisfies $f(x)=f(\eta_X)$, then $x=\eta_X$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.21.10 (tag 02NH), p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
universe u

theorem WeilConjectures.CurveTrace.Nonreduced.eq_genericPoint_of_locallyQuasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
    [IrreducibleSpace X] (x : X) (h : f x = f (genericPoint X)) : x = genericPoint X := by sorry
