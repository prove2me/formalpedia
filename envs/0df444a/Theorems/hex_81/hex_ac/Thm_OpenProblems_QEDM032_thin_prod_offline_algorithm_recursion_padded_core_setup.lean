-- Prove2me | Theorems.hex_81.hex_ac.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion_padded_core_setup
-- name    : OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion_padded_core_setup
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-03T22:58:51.110247+00:00
-- url     : https://prove2.me/theorems/81aca246-23db-5fd3-9d8a-1a81897a4e62
-- title:
--   QED-M032: setup phase of the padded pruned five-term recursion
-- statement:
--   **Setup phase of the arithmetic core of the padded pruned five-term recursion.**
--
--   Let $\varepsilon,c,y,\gamma$ satisfy the hypotheses of `thin_prod_offline_construction`: $\varepsilon>0$, $c>1$, $0<y<1$, $f(y)<0$, $b_c(y)<0$, $0<\gamma$, $\gamma<-\max\{f(y),b_c(y)\}/(2\ln 2)$ and $A(c)+\gamma\ln 2<(\ln 2)/\varepsilon$.  For every entry-size exponent $K$ there are a word-RAM program $A$ and a constant $C>0$ such that $A$ is well formed up to its exit (every jump target is inside the program and no instruction is `halt`), and for every padded instance $x$, every word size $w$ and every configuration $s$ satisfying the calling convention `ReadyInput A.wc w (bandedEnc x) s`, the program reaches its end after $t$ steps for some
--   $$
--   t\le \left\lfloor C\,\mathrm{setupOps}(c,N,D,|W|)+C\right\rfloor,
--   $$
--   leaving a list $e$ with `QEDIsSetup c x e` in the output cells: $e$ is the banded layout followed by the encodings of two re-indexing maps $\Gamma$ and $\Delta$ that have at least `goodSetCount c x.D` good sets (or, when $D=1$, $e$ is just the banded layout).  Every word of $e$ is less than $2^w$.
--
--   The phase computes the $\mathbb F_2$-linear re-indexing maps of Majdoddin, Section 4, and searches the sets of $m$ levels for good ones.  The search is the conditional-expectation argument of Tomar, Section 5: a random pair of maps has at least a $1/144$ fraction of good sets in expectation, so one can find `blockCount c D / 144` of them in the stated budget.  Because the program is halt-free and falls through into the recursion phase, the two phases compose without a jump.
--
--   **Formalization Note** The output is the full list left in `M[0..R0-1]`, and the bound on its words is the extra conjunct that lets the recursion phase treat it as an input under the same word size.  The budget is `setupOps`, the share of the setup cost that belongs to this phase.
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

namespace OpenProblems.QEDM032

/-- The setup phase of the arithmetic core: a halt-free program that reads the banded layout of a
padded instance and appends the encodings of two re-indexing maps with at least `goodSetCount`
good sets, within the setup profile. -/
theorem thin_prod_offline_algorithm_recursion_padded_core_setup
    (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ WFProgNoHalt A.prog ∧
      ∀ (x : PadInst ε K) (w : ℕ) (s : WRCfg),
        ReadyInput A.wc w (bandedEnc x) s →
        ∃ (t : ℕ) (out : List ℕ),
          t ≤ wrBudget C (setupOps c x.N x.D x.pairs.length) ∧
          RunsThrough A.prog w s t out ∧
          QEDIsSetup c x out ∧
          (∀ z ∈ out, z < 2 ^ w) := by sorry
