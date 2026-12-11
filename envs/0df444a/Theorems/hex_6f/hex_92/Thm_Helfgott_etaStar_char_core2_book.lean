-- Prove2me | Theorems.hex_6f.hex_92.Thm_Helfgott_etaStar_char_core2_book
-- name    : Helfgott.etaStar_char_core2_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T14:32:01.70954+00:00
-- url     : https://prove2.me/theorems/6f923dae-6c26-59b5-a7b5-e76a289b7daf
-- title:
--   Character-sum core (distance form): $\|S_{\eta_*}(\alpha,x)\|\le 0.0121\,x/49$ from two-sided arc displacement
-- statement:
--   ## Character-sum core of the base gap (distance form)
--
--   Let $x\ge49\cdot10^{25}$, $y=x/49$, $1\le q\le 3\cdot10^5$, $(a,q)=1$, and let $\alpha$ be a circle point satisfying the **two-sided** displacement bound
--   $$\frac{600000}{49\,q}\;\le\;\operatorname{dist}(\alpha,a/q)\cdot y\;<\;\frac{8\cdot150000}{q}.$$
--   Then
--   $$\|S_{\eta_*}(\alpha,x)\|\;\le\;0.0121\,y=\frac{0.0121\,x}{49}.$$
--
--   This is the analytic heart of the base gap (Helfgott, Cor.\,7.1.3). The argument:
--
--   1. **Reduction to the base modulus.** Since $\eta_*(t)=\eta(49t)$ and $y=x/49$, the weighted sum $S_{\eta_*}(\alpha,x)=\sum_n\Lambda(n)\eta(n/y)\,e(n\alpha)$ is $S_c(\alpha)$ with $c_n=\Lambda(n)\eta(n/y)$.
--
--   2. **Character expansion.** By `norm_expTsum_le_of_chars_book`, $\|S_c(\alpha)\|\le D+\|M\|/\varphi(q)+\sqrt q\,(E+D)$.
--
--   3. **Non-coprime part.** By `sum_noncoprime_le_book`, $D\le6.2\cdot84\log q+1\le2\cdot10^{-9}y$ (using $y^2\le2^{84}$).
--
--   4. **Principal character.** By `norm_fourier_etaU_le_book`, $|M|\le c_0\sqrt{\pi/2}\,y/(2\pi\delta)^2$ with $c_0=31.521$; the lower bound $|\delta|\ge600000/(49q)$ gives $\|M\|/\varphi(q)\le0.01125\,y$.
--
--   5. **Non-principal characters.** By `cor_7_1_3_book` (Helfgott, Cor.\,7.1.3, via Platt GRH), $E\le(1.4874\cdot10^{-6}+10^{-17})\,y$; the upper bound $|\delta|<8\cdot150000/q$ is the hypothesis $|\delta|\le4\cdot3\cdot10^5/q$.
--
--   6. **Assembly.** By `etaStar_char_assembly_book`, the total $D+\|M\|/\varphi(q)+\sqrt q\,(E+D)\le0.0121\,y$.
--
--   The **upper** bound $|\delta|<8\cdot150000/q$ enters the hypothesis of `cor_7_1_3_book`; the **lower** bound $|\delta|\ge600000/(49q)$ controls the size of the principal-character term $M=\hat\eta(-\delta)\,y$. The interplay of these two bounds is what makes the base gap work.
--
--   This node is released as **Open**; its proof combines the five sibling children listed above.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/BaseGap2.lean` `norm_S_etaStar_le_gap` (lines 233–401) + `BaseGap.lean` `norm_expTsum_le_of_chars`; AddCircle transport.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/BaseGap2.lean norm_S_etaStar_le_gap (AddCircle transport, distance-form hypotheses)

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_71.hex_3f.Def_Helfgott_coprimePart
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
open MeasureTheory FourierTransform
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem etaStar_char_core2_book (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (hqle : (q : ℝ) ≤ 300000)
    (hcop : IsCoprime a (q : ℤ)) (α : AddCircle (1 : ℝ))
    (hlo : (600000 : ℝ) / (49 * (q : ℝ)) ≤
      dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49))
    (hhi : dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49) < 8 * 150000 / (q : ℝ)) :
    ‖coordinatedExpSum etaStar x α‖ ≤ 0.0121 * (x / 49) := by sorry

end Helfgott
