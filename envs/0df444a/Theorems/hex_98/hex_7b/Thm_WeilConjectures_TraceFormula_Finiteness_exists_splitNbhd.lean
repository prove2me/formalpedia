-- Prove2me | Theorems.hex_98.hex_7b.Thm_WeilConjectures_TraceFormula_Finiteness_exists_splitNbhd
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_splitNbhd
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:44.058574+00:00
-- url     : https://prove2.me/theorems/987b9e40-2f92-5e89-a37c-d444543963b5
-- title:
--   Finite étale covers split étale-locally
-- statement:
--   For $\pi$ finite étale, every point $w$ of an étale $W$ lies in the image of a split neighbourhood `SplitNbhd π W`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3a.hex_c5.Def_WeilConjectures_TraceFormula_FinitenessTraceLocal

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {X Y : Scheme.{u}} (π : Y ⟶ X) [AlgebraicGeometry.Etale π]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem WeilConjectures.TraceFormula.Finiteness.exists_splitNbhd [IsFinite π] (W : X.Etale) (w : W.left) :
    ∃ D : SplitNbhd π W, w ∈ Set.range D.k.left := by sorry
