-- Prove2me | Theorems.hex_d8.hex_56.Thm_Helfgott_cor_9_3_3_char_new_book
-- name    : Helfgott.cor_9_3_3_char_new_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-09T07:07:57.39682+00:00
-- url     : https://prove2.me/theorems/d856f5fa-9275-57b7-b94c-4b8164f0c718
-- title:
--   [H, Cor 9.3.3] explicit formula for a primitive χ mod q ≥ 2: the error is `err933New`
-- statement:
--   ## [H, Cor 9.3.3], `q ≥ 2`: the smoothed explicit formula for a primitive character
--
--   Let $x\ge 4$, $q\ge 2$, $\chi$ a primitive Dirichlet character modulo $q$, $T_0\ge\max(10\pi|\delta|,50)$. Then
--   $\|S_\chi(\delta/x)\|=\|\sum_n \Lambda(n)\,\eta_\star(n/x)\,\chi(n)\,e(n\delta/x)\|\le \mathrm{err933New}(q,T_0,\delta,x)\cdot x$,
--   where $\mathrm{err933New}=E_{2,b}+1.37259\,E_{1,b}/\sqrt{x}+1.92182\,E_{0,b}/x+2.74517\,V_b/(2\pi x\sqrt{x})$.
--   There is **no** main term for $q\ge2$ (the principal character contribution is absent for primitive $\chi\ne 1$ and vanishes here).
--
--   This is the deep analytic input: the explicit formula for $L(s,\chi)$ with the GRH hypothesis `GRHUpTo χ T0`,
--   whose zero sums are controlled by the window counts $Z_L,Z_3$ built on Jensen's bound $B'_T$. It is cited from [H, §9.3],
--   not re-proved in this project (cf. `MajorArcs/Cor933.lean`, `cor_9_3_3`).
-- source:
--   [H, Cor 9.3.3]; calr3/ternary-goldbach MajorArcs/Cor933.lean (cor_9_3_3)

import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
import Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError
open MeasureTheory FourierTransform
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem cor_9_3_3_char_new_book {x : ℝ} (hx : (4 : ℝ) ≤ x) (δ : ℝ) {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T0 : ℝ}
    (hT0 : max (10 * π * |δ|) 50 ≤ T0) :
    ‖Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / x) : ℝ) : ℂ))
        ((δ / x : ℝ) : AddCircle (1 : ℝ))‖ ≤ err933New q T0 δ x * x := by sorry

end Helfgott
