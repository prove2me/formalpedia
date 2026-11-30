-- Prove2me | Theorems.hex_ba.hex_00.Thm_N25_Endgame_unitPlaneToXHGood25_surjective
-- name    : N25.Endgame.unitPlaneToXHGood25_surjective
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:10:17.140231+00:00
-- url     : https://prove2.me/theorems/ba00eed9-4a26-4144-9632-df2063642c79
-- title:
--   The unit-plane function field surjects onto the modular function field
-- statement:
--   Let $p$ be prime with $p=2$ or $p=3$, let $K$ be a field of characteristic $p$, let $E_K$ be the function field of the plane model whose coordinates are the two modular-unit functions, and let $F_K$ be the level-$25$ modular function field. Let $θ_K:E_K→ₐ[K]F_K$ send the plane coordinates to $U_0$ and $U_0/U_1$. Then
--
--   $$θ_K(E_K)=F_K.$$
--
--   This upgrades unit generation to surjectivity of the explicit plane-model map.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Mathlib
import Definitions.hex_8c.hex_46.Def_N25_UnitPlaneModularMapGoodCharacteristic
import Definitions.hex_b0.hex_09.Def_N25_UnitPlaneFieldPointLiftOverField
import Definitions.hex_2e.hex_46.Def_N25_UnitLaurentField
import Definitions.hex_85.hex_90.Def_N25_CoefficientMap
import Theorems.hex_61.hex_46.Thm_ModularCurve_qExpFunctionFieldC_eq_adjoin_image_coeffMap_qExpFunctionFieldC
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
import Theorems.hex_bb.hex_f5.Thm_ValuationSubring_exists_isFrobeniusAt_rat
import Theorems.hex_05.hex_11.Thm_ValuationSubring_charP_residueField_of_liesOverPrime
import Theorems.hex_8d.hex_42.Thm_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
import Definitions.hex_9f.hex_2a.Def_N25_UnitSeries
import Theorems.hex_3d.hex_22.Thm_ModularCurve_relfinrank_adjoin_image_coeffMap_eq_relfinrank_of_le

open N25
open N25.Endgame

theorem N25.Endgame.unitPlaneToXHGood25_surjective
    (p : ℕ) [Fact p.Prime] (hp : p = 2 ∨ p = 3)
    (K : Type*) [Field K] [CharP K p] :
    Function.Surjective (unitPlaneToXHGood25 p hp K) := by sorry
