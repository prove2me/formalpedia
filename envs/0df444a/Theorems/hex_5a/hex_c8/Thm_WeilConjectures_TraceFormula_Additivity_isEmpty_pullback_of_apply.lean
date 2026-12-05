-- Prove2me | Theorems.hex_5a.hex_c8.Thm_WeilConjectures_TraceFormula_Additivity_isEmpty_pullback_of_apply
-- name    : WeilConjectures.TraceFormula.Additivity.isEmpty_pullback_of_apply
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:01:38.405824+00:00
-- url     : https://prove2.me/theorems/5ac85961-6cdc-56cc-9d51-b9f4f42f8673
-- title:
--   A fibre product with a map landing in the removed closed set is empty
-- statement:
--   Let $p:X'\to X$, $L$ a locally closed $W\subset X$ (`LocClosed`), $\sigma:Y'\to X'$ and $t\in T$. If $p(\sigma(y))=i_Z(k(t))$ for every $y\in Y'$, then the fibre product of $\sigma$ with the inclusion of $p^{-1}(W)$ into $X'$ is empty.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8e.hex_47.Def_WeilConjectures_TraceFormula_AdditivityCompactSheaf

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Additivity
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian
open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.TraceFormula.Additivity.isEmpty_pullback_of_apply {X X' Y' : Scheme.{0}} (p : X' ⟶ X) (L : LocClosed X)
    (σ : Y' ⟶ X') (t : L.T) (hσ : ∀ y, p (σ y) = L.iZ (L.k t)) :
    IsEmpty ↑(pullback (j' p L ≫ iZ' p L) σ) := by sorry
