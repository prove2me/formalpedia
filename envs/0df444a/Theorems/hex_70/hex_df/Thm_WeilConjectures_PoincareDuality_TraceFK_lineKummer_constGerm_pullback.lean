-- Prove2me | Theorems.hex_70.hex_df.Thm_WeilConjectures_PoincareDuality_TraceFK_lineKummer_constGerm_pullback
-- name    : WeilConjectures.PoincareDuality.TraceFK.lineKummer_constGerm_pullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:38:25.575774+00:00
-- url     : https://prove2.me/theorems/70df073e-d021-5b2f-939e-e148ca3e1407
-- title:
--   Germs of constant sections under pullback
-- statement:
--   The germ of a constant section of $M$ is preserved by pullback.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_93.Def_WeilConjectures_HigherDirectImage_SpConst

open WeilConjectures
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Sp (constGerm)

theorem WeilConjectures.PoincareDuality.TraceFK.lineKummer_constGerm_pullback {X Y : Scheme.{0}} (f : Y ⟶ X)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ Y)
    (M : Ab.{1}) (m : M) :
    (Scheme.pointSmallEtale p).sheafFiber.map (constIso f M).hom
      ((sheafFiberPullbackIso f p).hom.app (const X M)
        (constGerm (p ≫ f) M m)) = constGerm p M m := by sorry
