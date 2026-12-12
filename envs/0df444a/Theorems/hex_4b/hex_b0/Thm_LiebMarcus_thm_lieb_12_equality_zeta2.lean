-- Prove2me | Theorems.hex_4b.hex_b0.Thm_LiebMarcus_thm_lieb_12_equality_zeta2
-- name    : LiebMarcus.thm_lieb_12_equality_zeta2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:36:53.511416+00:00
-- url     : https://prove2.me/theorems/4bb0e659-2b7c-5e67-8039-85b986d95928
-- title:
--   Thm lieb 12 equality zeta2: Exact equality at H_{zeta_2}(e, d): b1 = e*d, b2 = -e*d, c = d^2 - 2*e^2, D = d^2
-- statement:
--   Exact equality at H_{zeta_2}(e, d): b1 = e*d, b2 = -e*d, c = d^2 - 2*e^2, D = d^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LiebMarcus.thm_lieb_12_equality_zeta2` from `lean/LiebMarcusStability.lean` (`ARR-2026-2QFNHA1BMR8MTBCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "An Exact Real-versus-Complex Exponential Phase Transition in Lieb's Permanent Inequality and Quantitative Marcus Stability on the Elliptope", AIRR.SCIENCE record ARR-2026-2QFNHA1BMR8MTBCX, https://airr.science/papers/ARR-2026-2QFNHA1BMR8MTBCX/ — lean/LiebMarcusStability.lean#L561-L610

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem LiebMarcus.thm_lieb_12_equality_zeta2 (d e : Int) :
    let D := d * d
    let b1 : GInt := ⟨e * d, 0⟩
    let b2 : GInt := ⟨-(e * d), 0⟩
    let c : GInt := ⟨d * d - 2 * e * e, 0⟩
    let s := b1.normSq + b2.normSq
    let R := 2 * (GInt.mul (GInt.mul (GInt.conj b1) b2) c).re
    let X := D * s + R
    D * X = s * s := by sorry
