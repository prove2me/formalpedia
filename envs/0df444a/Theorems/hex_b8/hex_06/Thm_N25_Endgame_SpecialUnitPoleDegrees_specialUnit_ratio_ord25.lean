-- Prove2me | Theorems.hex_b8.hex_06.Thm_N25_Endgame_SpecialUnitPoleDegrees_specialUnit_ratio_ord25
-- name    : N25.Endgame.SpecialUnitPoleDegrees.specialUnit_ratio_ord25
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:55:56.046065+00:00
-- url     : https://prove2.me/theorems/b806e956-ac35-4560-ab49-ebf93041feb8
-- title:
--   The order of a modular-unit ratio is the difference of orders
-- statement:
--   Let $p$ be prime, let $R$ be a level-$25$ reduction datum at $p$, let $κ_R$ be its residue field, let $F_R$ be the special function field, and let $U_0,U_1∈F_R$ be the first two nonzero reduced modular units. For every place $P$ of $F_R$,
--
--   $$ord_P(U_0/U_1)=ord_P(U_0)-ord_P(U_1).$$
--
--   This converts the known divisor tables for the individual units into the divisor table for their ratio.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Mathlib
import Definitions.hex_b9.hex_a1.Def_N25_Units
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
import Definitions.hex_5f.hex_b5.Def_N25_UnitOrders
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Theorems.hex_ea.hex_2c.Thm_ModularCurve_transcendental_jqModC
import Definitions.hex_8d.hex_52.Def_ModularCurve_X0ModL
import Theorems.hex_17.hex_78.Thm_ModularCurve_exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
import Theorems.hex_79.hex_b9.Thm_ModularCurve_finiteDimensional_and_finrank_adjoin_le_of_eq_coeffMap
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_da.hex_7d.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional
import Theorems.hex_51.hex_f0.Thm_AlgebraicCurve_constantsAreBase_of_deg_eq_one
import Theorems.hex_db.hex_ab.Thm_ModularCurve_deg_qInftyPlaceBar
import Theorems.hex_3b.hex_f7.Thm_ModularCurve_order_jqModC
import Theorems.hex_5d.hex_81.Thm_AlgebraicCurve_Place_transcendental_of_ord_ne_zero
import Theorems.hex_57.hex_d2.Thm_AlgebraicCurve_Divisor_degree_eq_finrank_adjoin_of_eq_max_neg_ord
import Theorems.hex_dd.hex_a9.Thm_AlgebraicCurve_IsCurveOver_finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType

set_option autoImplicit false
open AlgebraicCurve N25.Endgame
open N25
open N25.Endgame
open N25
variable {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) (R : RedDatum25 p)
include hp
omit hp

theorem N25.Endgame.SpecialUnitPoleDegrees.specialUnit_ratio_ord25 (P : SpecialPlace R.A) :
    P.ord (U25C (κ R.A) 0 / U25C (κ R.A) 1) =
      P.ord (U25C (κ R.A) 0) - P.ord (U25C (κ R.A) 1) := by sorry
