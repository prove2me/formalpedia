-- Prove2me | Theorems.hex_a6.hex_a9.Thm_WeilConjectures_Etale_sq10Exchange_openFiniteTrace
-- name    : WeilConjectures.Etale.sq10Exchange_openFiniteTrace
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:13:01.48228+00:00
-- url     : https://prove2.me/theorems/a6a9a2ef-0ad7-5d35-89f9-65614a3ab827
-- title:
--   The ordinary exchange and the trace of a finite model
-- statement:
--   For a square $(t,r,p,k)$ with $t$, $k$ open and $r$, $p$ finite, an open $i$ and $B$, the exchange at $B_U$ followed by the trace of $(it,p)$ equals $k_!$ of the trace of $(i,r)$ followed by the augmentation of $\iota_U$ (condition (Var 2) in degree $0$ along the open $\iota_U$).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3, (Var 1) and (Var 2), pp. 263–264. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Definitions.hex_a4.hex_9e.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceConstZeroReadbackHeavy
import Mathlib
import Definitions.hex_8a.hex_c2.Def_WeilConjectures_Etale_Sq10Restrict

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.sq10Exchange_openFiniteTrace {U M P Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (t : M ⟶ P) [IsOpenImmersion t] (r : M ⟶ Y) [IsFinite r] (p : P ⟶ Q) [IsFinite p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (H : IsPullback t r p k)
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)]
    [Flat ((i ≫ t) ≫ p)] [LocallyOfFinitePresentation ((i ≫ t) ≫ p)] (B : Ab.{1}) :
    (sq10Exchange i t r p k H).app (const U B) ≫ openFiniteConstTrace (i ≫ t) p B =
      (shriek k).map ((qfTraceConst (openFiniteModel i r)).app B) ≫ etaleAug k B := by sorry
