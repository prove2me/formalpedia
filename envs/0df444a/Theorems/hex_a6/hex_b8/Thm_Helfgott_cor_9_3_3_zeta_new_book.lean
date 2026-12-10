-- Prove2me | Theorems.hex_a6.hex_b8.Thm_Helfgott_cor_9_3_3_zeta_new_book
-- name    : Helfgott.cor_9_3_3_zeta_new_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T07:41:52.967165+00:00
-- url     : https://prove2.me/theorems/a6b8e381-11b0-548b-9ab2-0e44c1f15924
-- title:
--   [H, Cor 9.3.3], modulus 1 (explicit formula, ζ main term)
-- statement:
--   Let $x\ge 4$, $\chi$ the primitive character modulo $1$ and $\delta$ real with $\max(10\pi|\delta|,50)\le 10^8$. Then the smoothed sum $S_\chi(\delta/x)=\sum\Lambda(n)\eta(n/x)\chi(n)e(n\delta/x)$ differs from the zeta main term $\widehat{\eta}(-\delta)\,x$ by at most $\mathrm{err}_{9.3.3}^{\zeta}(10^8,\delta,x)\,x$, where $\mathrm{err}^{\zeta}_{9.3.3}$ is the explicit error term of [H, Cor 9.3.3] with $T_0=10^8$ (geometric sum over zeros plus the vertical-line contribution). This is the ζ analogue of the $q\ge2$ statement and is cited from the book.
-- source:
--   Helfgott, *The ternary Goldbach conjecture* (book draft), Cor 9.3.3, ζ case

import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
import Definitions.hex_04.hex_0f.Def_Helfgott_Cor713ZetaError
open MeasureTheory FourierTransform
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem cor_9_3_3_zeta_new_book {x : ℝ} (hx : (4 : ℝ) ≤ x) {δ : ℝ}
    (hδ : max (10 * π * |δ|) 50 ≤ (1e8 : ℝ)) (χ : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive) :
    ‖Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / x) : ℝ) : ℂ))
        ((δ / x : ℝ) : AddCircle (1 : ℝ)) -
        𝓕 (fun u => (etaU u : ℂ)) (-δ) * x‖ ≤ err933Z 1e8 δ x * x := by sorry

end Helfgott
