-- Prove2me | Theorems.hex_52.hex_55.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion_padded_core_recursion_goodsets
-- name    : OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion_padded_core_recursion_goodsets
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-03T23:44:11.836486+00:00
-- url     : https://prove2.me/theorems/52553af9-7659-52ad-85f8-26e4b2f53ede
-- title:
--   QED-M032: good-set phase of the recursion of the padded pruned five-term recursion
-- statement:
--   **Good-set phase of the recursion of the padded pruned five-term recursion.**
--
--   Let $\varepsilon,c,y,\gamma$ satisfy the hypotheses of `thin_prod_offline_construction`: $\varepsilon>0$, $c>1$, $0<y<1$, $f(y)<0$, $b_c(y)<0$, $0<\gamma$, $\gamma<-\max\{f(y),b_c(y)\}/(2\ln 2)$ and $A(c)+\gamma\ln 2<(\ln 2)/\varepsilon$.  For every entry-size exponent $K$ there are a word-RAM program $A$ and a constant $C>0$ such that $A$ is well formed up to its exit (every jump target is inside the program and no instruction is `halt`), and for every padded instance $x$, every word size $w$, every list $e$ with `QEDIsSetup c x e` and every configuration $s$ satisfying the calling convention `ReadyInput A.wc w e s`, the program reaches its end after $t$ steps for some
--   $$
--   t\le \left\lfloor C\,\mathrm{goodSetOps}(c,N,D)+C\right\rfloor,
--   $$
--   leaving a list $e'$ in the output cells with `QEDIsRecInput c x e e'`: $e'$ is $e$ followed by the encodings of a full list of `goodSetCount c x.D` good sets of $m$ levels (or $e'=e$ when $D=1$ and $e$ is the banded layout).  Every word of $e'$ is less than $2^w$, and the extension is bounded by
--   $$
--   |e'|+1\le (|e|+1)^{\mathrm{planSlack}(c)}.
--   $$
--
--   The phase decodes $\Gamma$ and $\Delta$ from the tail of the setup encoding, enumerates the $m$-element subsets of the $L$ levels, and checks the two goodness conditions of `qedGoodSets`: the columns of $\Gamma$ at $Q$ and the columns of $\Delta$ at the complement of $Q$ must both be bases, which is tested on the $2^m$ subset sums.  It appends the indicator rows of the first `goodSetCount c x.D` good sets it finds.  The setup encoding guarantees that at least that many exist, by the counting argument of Majdoddin, arXiv:2610.17420, Lemma 4.1.  The budget is the first term $N L^4$ of `setupOps`; the search reads only the header and the $L^2$ words of $\Gamma$ and $\Delta$, never the matrices $X$ and $Y$.
--
--   **Formalization Note** The output is the full list left in $M[0..R_0-1]$, and the bound on its words is the extra conjunct that lets the recursion kernel treat it as an input under the same word size.  The length bound is the fixed-exponent growth used in the composition; it follows from `goodSetCount c D ≤ 2^L`, `L ≤ ⌈c⌉(m+1)`, `4^m = padDim D ≤ 4D` and `D ≤ |bandedEnc x| ≤ |e|`.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16; building on Majdoddin, arXiv:2610.17420, Sections 3-6 and Lemma 4.1, and Alman-Vassilevska Williams, arXiv:2610.06783, Section 2.4.2 and Lemma 10.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
import Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion
import Definitions.hex_7d.hex_f9.Def_QED_M032_Padding
import Definitions.hex_82.hex_13.Def_QED_M032_Banded
import Definitions.hex_55.hex_2e.Def_QED_M032_Setup
import Definitions.hex_69.hex_66.Def_QED_M032_RecursionPlan

namespace OpenProblems.QEDM032

/-- The good-set phase of the recursion: given the setup encoding of the re-indexing maps, a
halt-free program selects a full list of `goodSetCount c D` good sets of levels and appends their
encodings to the setup encoding, within the `N L⁴` share of the setup profile. -/
theorem thin_prod_offline_algorithm_recursion_padded_core_recursion_goodsets
    (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ WFProgNoHalt A.prog ∧
      ∀ (x : PadInst ε K) (w : ℕ) (e : List ℕ) (s : WRCfg),
        QEDIsSetup c x e →
        ReadyInput A.wc w e s →
        ∃ (t : ℕ) (e' : List ℕ),
          RunsThrough A.prog w s t e' ∧
          t ≤ wrBudget C (goodSetOps c x.N x.D) ∧
          e'.length + 1 ≤ (e.length + 1) ^ planSlack c ∧
          (∀ a < e'.length, e'.getD a 0 < 2 ^ w) ∧
          QEDIsRecInput c x e e' := by sorry
