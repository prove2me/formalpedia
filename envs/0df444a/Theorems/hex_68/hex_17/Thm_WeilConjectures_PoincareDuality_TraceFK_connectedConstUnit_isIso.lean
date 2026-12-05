-- Prove2me | Theorems.hex_68.hex_17.Thm_WeilConjectures_PoincareDuality_TraceFK_connectedConstUnit_isIso
-- name    : WeilConjectures.PoincareDuality.TraceFK.connectedConstUnit_isIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:54.31308+00:00
-- url     : https://prove2.me/theorems/6817244f-88fe-5f14-b9c8-8fc36db2354b
-- title:
--   Global sections of a constant sheaf on a connected scheme
-- statement:
--   On a connected scheme $X$, the unit $A\to\Gamma(X,A_X)$ of the constant sheaf is an isomorphism.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed

open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.connectedConstUnit_isIso (X : Scheme.{0}) [ConnectedSpace X] (A : Ab.{1}) :
    IsIso ((constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} (termIsTerminal X)).unit.app A) := by sorry
