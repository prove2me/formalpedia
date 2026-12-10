-- Prove2me | Theorems.hex_8c.hex_11.Thm_Helfgott_cor_9_3_3_zeta_regulator
-- name    : Helfgott.cor_9_3_3_zeta_regulator
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T08:18:54.263076+00:00
-- url     : https://prove2.me/theorems/8c1151a4-6465-54ce-be10-9a2571fc5836
-- statement:
--   Helfgott Corollary 9.3.3 for the principal character modulo one: twisted von Mangoldt sum Schi(beta) with smoothing eta equals the Fourier main term plus an explicit error bounded by err933Z(1e8,delta,x)*x. The bound rests on Platt's verification of GRH for primitive characters of conductor at most 300000 up to height 1e8 and a Mellin-Parseval computation of the smoothing transform; it is isolated here as an Open regulator.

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

theorem cor_9_3_3_zeta_regulator {x : ℝ} (hx : (4 : ℝ) ≤ x) {δ : ℝ}
    (hδ : max (10 * π * |δ|) 50 ≤ (1e8 : ℝ)) (χ : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive) :
    ‖Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / x) : ℝ) : ℂ)) ((δ / x : ℝ) : AddCircle (1 : ℝ)) -
        𝓕 (fun u => (etaU u : ℂ)) (-δ) * x‖ ≤ err933Z 1e8 δ x * x := by sorry

end Helfgott
