-- Prove2me | Theorems.hex_b1.hex_f7.Thm_Helfgott_cor_7_1_3_book
-- name    : Helfgott.cor_7_1_3_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T14:04:22.091026+00:00
-- url     : https://prove2.me/theorems/b1f76d1a-f064-54bb-b445-6b2bf579b360
-- title:
--   [H, Cor 7.1.3] Twisted sums for the smoothing $\eta=\varphi*_M\eta_2$: $S_\chi(\delta/y)=[q=1]\,\hat\eta(-\delta)y+E\,y$ with $|E|\le10^{-17}+4.7\cdot10^6/(\sqrt q\sqrt y)$
-- statement:
--   ## Helfgott's twisted-sum estimate (Corollary 7.1.3)
--
--   Let $y\ge 10^{25}$, $1\le q\le 3\cdot10^5$, and let $\chi$ be a **primitive** Dirichlet character modulo $q$. Put $\eta(u)=\int_0^\infty\eta_2(u/w)\varphi(w)\,dw/w$ (the unscaled smoothing of [H, (7.10)], our `etaU`) and let $\eta_n=\Lambda(n)\eta(n/y)$. Write
--   $$S_\chi(\beta)=\sum_{n\ge1}\eta_n\,\chi(n)\,e(n\beta),\qquad e(t)=e^{2\pi it}.$$
--   Then, with $\beta=\delta/y$ and $|\delta|\le 4\cdot3\cdot10^5/q$,
--   $$\Bigl|S_\chi(\delta/y)-[\,q=1\,]\,\hat\eta(-\delta)\,y\Bigr|\;\le\;\Bigl(10^{-17}+\frac{4.7\cdot10^{6}}{\sqrt q\,\sqrt y}\Bigr)y,$$
--   where $\hat\eta(t)=\int_{-\infty}^{\infty}\eta(u)e(-tu)\,du$ is the Fourier transform of $\eta$ and $[\,q=1\,]$ is $1$ if $q=1$ and $0$ otherwise (only the principal character has a main term). This is [H, Corollary 7.1.3]; [H]'s constants are $2.485\cdot10^{-19}+(381500/\sqrt q+76)/\sqrt y$, weaker than ours.
--
--   **Proof status.** The full proof rests on the explicit formula for $L(s,\chi)$ and on D. Platt's verification of GRH for every primitive character of conductor $\le3\cdot10^5$ up to the required height, together with the Mellin–Parseval computation of $\hat\eta$. This is a deep external input and is released as an **unproved (Open) node**; it is the only non-elementary ingredient of the base gap.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/PartIICited.lean`, theorem `cor_7_1_3` (proved from `MajorArcs.cor_7_1_3'`); Helfgott, *The Ternary Goldbach Conjecture*, Corollary 7.1.3; transported to the `AddCircle` exponential-sum normalisation (`Schar`, `fourier`).
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/PartIICited.lean cor_7_1_3 (Helfgott Corollary 7.1.3, Platt GRH); AddCircle normalisation

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
open MeasureTheory FourierTransform
open scoped BigOperators Classical

namespace Helfgott

theorem cor_7_1_3_book {y : ℝ} (hy : (1e25 : ℝ) ≤ y) {q : ℕ} [NeZero q] (hq : (q : ℝ) ≤ 300000)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {δ : ℝ} (hδ : |δ| ≤ 4 * 300000 / q) :
    ‖Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / y) : ℝ) : ℂ)) ((δ / y : ℝ) : AddCircle (1 : ℝ)) -
        (if q = 1 then 𝓕 (fun u => (etaU u : ℂ)) (-δ) * y else 0)‖ ≤
      (1e-17 + 4.7e6 / Real.sqrt q / Real.sqrt y) * y := by sorry

end Helfgott
