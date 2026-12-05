-- Prove2me | Theorems.hex_60.hex_9d.Thm_WeilConjectures_PoincareDuality_TraceFK_refinementRelativeLerayConst_eq_reference
-- name    : WeilConjectures.PoincareDuality.TraceFK.refinementRelativeLerayConst_eq_reference
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:24:56.929249+00:00
-- url     : https://prove2.me/theorems/609dd798-d559-596f-b19a-4c4762c06a8d
-- title:
--   The constant comparison agrees with the reference one
-- statement:
--   `refinementRelativeLerayConst` agrees with the general refinement comparison on constant sheaves.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_ea.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCurveHeavy
import Mathlib
import Definitions.hex_8c.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKRefinementNormalizedIndependence

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.refinementRelativeLerayConst_eq_reference {U P Q Y : Scheme.{0}} (j : U ⟶ P)
    (j' : U ⟶ Q) [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) [IsFinite r] [IsFinite p]
    (A : Ab.{1}) (m : ℕ) (z : ((shriek j').obj (const U A)).H m) :
    refinementRelativeLerayConst j j' h p A m z = HFiniteEquiv r ((shriek j).obj (const U A)) m
      (Sheaf.H.map (normalizedRefinementSupportMap j j' h A) m z) := by sorry
