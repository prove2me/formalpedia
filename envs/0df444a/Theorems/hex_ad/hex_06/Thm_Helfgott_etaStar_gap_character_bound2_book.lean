-- Prove2me | Theorems.hex_ad.hex_06.Thm_Helfgott_etaStar_gap_character_bound2_book
-- name    : Helfgott.etaStar_gap_character_bound2_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T13:26:26.399613+00:00
-- url     : https://prove2.me/theorems/ad062661-196e-5b94-b9b6-9000f9c8e107
-- title:
--   Base gap, character-sum core (two-sided): $\|S_{\eta_*}(\alpha,x)\|\le 0.0121\,x/49$ with two-sided $|\delta|$ control
-- statement:
--   ## Base gap: the character-sum core (two-sided form)
--
--   Let $x\ge 49\cdot 10^{25}$, $y=x/49$, and let $q\le 300000$, $a\in\mathbb Z$ with $(a,q)=1$. Suppose $\alpha$ is near $a/q$ in the sense that, with $\delta$ defined by
--   $$\alpha=\frac aq+\frac{\delta}{y}\pmod 1,$$
--   one has the **two-sided** bound
--   $$\frac{600000}{49\,q}\;\le\;|\delta|\;<\;\frac{8\cdot150000}{q}.$$
--   Then
--   $$\bigl\|S_{\eta_*}(\alpha,x)\bigr\|\;\le\;0.0121\,y=\frac{0.0121\,x}{49}.$$
--
--   This is the analytic heart of the base gap (Helfgott, Corollary 7.1.3). The sum is split by $\gcd(n,q)$: the non-coprime part is bounded by the compactly supported von Mangoldt mass ($\le 6.2K\log q+1$); the coprime part is expanded over Dirichlet characters mod $q$; Bombieri's identity converts $\sum_b\psi(b)S(b/q+\beta)$ into $\tau(\psi)\,S_{\psi^{-1}}(\beta)$; and Corollary 7.1.3 bounds each twisted sum by $10^{-17}+4.7\cdot10^6/(\sqrt q\sqrt y)$. The upper bound $|\delta|<8\cdot150000/q$ feeds the principal-character (conductor-$1$) term; the lower bound $|\delta|\ge600000/(49q)$ suppresses the secondary contributions. Summing over $\le q\le300000$ residue classes with $y\ge10^{25}$ yields the uniform constant $0.0121$.
--
--   The geometric production of $q,a$ and of the two-sided displacement is separated into the companion lemma `etaStar_gap_point2_book`; the content here is the character-sum estimate itself.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/BaseGap2.lean` (`norm_S_etaStar_le_gap`), `TernaryGoldbach/MinorArcs/BaseGap.lean` (`norm_expTsum_le_of_chars`), and `TernaryGoldbach/MinorArcs/PartIICited.lean` (`cor_7_1_3`).
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/BaseGap2.lean norm_S_etaStar_le_gap (two-sided form), BaseGap.lean norm_expTsum_le_of_chars, PartIICited.lean cor_7_1_3 (Helfgott Corollary 7.1.3)

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_71.hex_3f.Def_Helfgott_coprimePart
import Definitions.hex_a9.hex_9b.Def_Helfgott_Schar
open MeasureTheory
open scoped BigOperators Classical

namespace Helfgott

theorem etaStar_gap_character_bound2_book (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (q : ℕ) (a : ℤ) (hq : 1 ≤ q) (hqle : (q : ℝ) ≤ 300000)
    (hcop : IsCoprime a (q : ℤ)) (α : AddCircle (1 : ℝ))
    (hlo : (600000 : ℝ) / (49 * (q : ℝ)) ≤
      dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49))
    (hhi : dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49) < 8 * 150000 / (q : ℝ)) :
    ‖coordinatedExpSum etaStar x α‖ ≤ 0.0121 * (x / 49) := by sorry

end Helfgott
