-- Prove2me | Theorems.hex_8b.hex_c5.Thm_BoundedPrimeGap_zhangLemma2_O4_shift_quantitative
-- name    : BoundedPrimeGap.zhangLemma2_O4_shift_quantitative
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T10:42:07.688905+00:00
-- url     : https://prove2.me/theorems/8bc515d3-a6f2-5b5a-ab43-40d335cc3a0d
-- title:
--   Zhang Lemma 2 (L2-SHIFT): contour shift and S1 main term
-- statement:
--   Zhang (2014), §3 Lemma 2 (L2-SHIFT) together with the §4 evaluation of $T_1^*$. After the contour is moved from $\sigma=1/L$ to $\sigma=-\kappa/L$, using the zero-free region of $\zeta$ and the horizontal-segment decay, the residue at $s=0$ gives
--   $$
--   \log(3x)S_1=\frac{1168}{293}M+O(\kappa_1 M),
--   \qquad \kappa_1<e^{-1200},
--   $$
--   with $M=Cx(\log x)^{k_0+2l_0+1}$. The statement is the peeled form consumed by the $S_1$ deviation estimate: it supplies the sieve weights $(R,\lambda,C,\kappa_1,\kappa_2)$ and bounds the contour-limit expression by the normalized main term. The constant $C$ absorbs the singular series and the combinatorial coefficient $C(2l_0,l_0)/(k_0+2l_0)!$.
--
--   Matches Zhang (2014), §3 Lemma 2, (L2-SHIFT), and §4 (4.19)-(4.21).
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_32.hex_d2.Def_ZhangLemma2Contour
open Filter
open Topology

namespace BoundedPrimeGap

theorem zhangLemma2_O4_shift_quantitative {h : Fin 3500000 → ℕ} (hh : IsAdmissible h) :
    ∃ R : ℕ, ∃ lam : (Fin 3500000 → ℕ) → ℝ,
    ∃ C : ℝ, 0 < C ∧
    ∃ κ1 : ℝ, 0 ≤ κ1 ∧ κ1 < Real.exp (-1200) ∧
    ∃ κ2 : ℝ, 0 ≤ κ2 ∧
      κ2 ≤ κ1 * ((3500000 : ℝ) * 3500361 * (293 / 292) / (361 * 362)) ∧
    ∀ᶠ x : ℕ in atTop,
      |Filter.limUnder atTop (fun T : ℝ =>
          (zhangLemma2ContourIntegralFull h x 1 (1 : ℝ) T).re) -
        ((1168 : ℝ) / 293) * zhangMainTerm x C|
        ≤ κ1 * (((1168 : ℝ) / 293) * zhangMainTerm x C) := by
  sorry

end BoundedPrimeGap
