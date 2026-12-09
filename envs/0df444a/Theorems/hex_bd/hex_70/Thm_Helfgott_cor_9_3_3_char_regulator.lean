-- Prove2me | Theorems.hex_bd.hex_70.Thm_Helfgott_cor_9_3_3_char_regulator
-- name    : Helfgott.cor_9_3_3_char_regulator
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-09T08:19:11.514097+00:00
-- url     : https://prove2.me/theorems/bd70caca-fed8-58ef-b623-dea92f7d5c24
-- statement:
--   Helfgott Corollary 9.3.3 for primitive nonprincipal characters: the twisted von Mangoldt sum with smoothing eta satisfies Schi(delta/x) bounded by err933New(q,T0,delta,x)*x. The bound rests on Platt's verification of GRH for primitive characters of conductor at most 300000 up to height T0 and a Mellin-Parseval computation; isolated here as an Open regulator.

import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
import Definitions.hex_04.hex_0f.Def_Helfgott_Cor713ZetaError
import Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError
open MeasureTheory FourierTransform
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem cor_9_3_3_char_regulator {x : ℝ} (hx : (4 : ℝ) ≤ x) (δ : ℝ) {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T0 : ℝ}
    (hT0 : max (10 * π * |δ|) 50 ≤ T0) :
    ‖Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / x) : ℝ) : ℂ)) ((δ / x : ℝ) : AddCircle (1 : ℝ))‖ ≤ err933New q T0 δ x * x := by sorry

end Helfgott
