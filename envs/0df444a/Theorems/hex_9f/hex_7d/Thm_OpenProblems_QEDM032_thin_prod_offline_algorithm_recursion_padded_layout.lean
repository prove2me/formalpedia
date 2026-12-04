-- Prove2me | Theorems.hex_9f.hex_7d.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion_padded_layout
-- name    : OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion_padded_layout
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-03T19:44:48.87825+00:00
-- url     : https://prove2.me/theorems/9f7d95d3-25ce-567a-ba9b-d6c5d536d0b4
-- title:
--   QED-M032: layout pass of the padded pruned five-term recursion
-- statement:
--   **The layout pass of the pruned five-term recursion on a padded instance.**
--
--   Let $\varepsilon,c,y,\gamma$ satisfy the hypotheses of `thin_prod_offline_construction`: $\varepsilon>0$, $c>1$, $0<y<1$, $f(y)<0$, $b_c(y)<0$, $0<\gamma$, $\gamma<-\max\{f(y),b_c(y)\}/(2\ln 2)$ and $A(c)+\gamma\ln 2<(\ln 2)/\varepsilon$.  For every entry-size exponent $K$ there are a deterministic word-RAM program $A$ and a constant $C>0$ such that the following holds for every padded instance $x$, every word size $w$ and every configuration $s$ satisfying the calling convention `ReadyInput A.wc w x.enc s`.  The program runs for at most
--   $$
--   \left\lfloor C\cdot\mathrm{encodingOps}(c,N,D)+C\right\rfloor
--   $$
--   steps, never executes a $\mathtt{halt}$ instruction, reaches the end of its code for the first time with the banded layout `bandedEnc x` in cells $0,\dots,R_0-1$, and every word of that output fits in $w$ bits.  All jump targets of $A$ lie inside its code, so it falls through its end into whatever code follows it.
--
--   The program copies the header and the $X$ block, transposes the $D\times N$ block of $Y$ through scratch memory, and copies the pair list.  This is the data-movement part of the setup: after it, the column bands of $Y$ are contiguous, which is what the recursion phase needs in order to walk them.  The budget $\mathrm{encodingOps}(c,N,D)$ dominates the $O(ND)$ work of the pass, since $\mathrm{encodingOps}(c,N,D)\ge ND$ for every padded instance.
--
--   **Formalization Note** The layout is the interface `bandedEnc` of the definition `QED_M032_Banded`.  The conjunct `WFProgNoHalt` says that the program has no `halt` and that its jumps stay inside, so the composite program of the parent falls through the layout pass into the arithmetic core.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16; building on Majdoddin, arXiv:2610.17420, Sections 3-6 and Lemma 6.1, and Alman-Vassilevska Williams, arXiv:2610.06783, Section 2.4.2 and Lemma 10.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker
import Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion
import Definitions.hex_7d.hex_f9.Def_QED_M032_Padding
import Definitions.hex_82.hex_13.Def_QED_M032_Banded

namespace OpenProblems.QEDM032

/-- The layout pass of the pruned five-term recursion: a halt-free program rewrites the encoding
of a padded instance into its banded layout, within the encoding budget.  The layout transposes
`Y` so that its column bands are contiguous; it is the input of the arithmetic core. -/
theorem thin_prod_offline_algorithm_recursion_padded_layout (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ WFProgNoHalt A.prog ∧
      ∀ (x : PadInst ε K) (w : ℕ) (s : WRCfg),
        ReadyInput A.wc w x.enc s →
        ∃ (t : ℕ) (out : List ℕ),
          t ≤ wrBudget C (encodingOps c x.N x.D) ∧
          RunsThrough A.prog w s t out ∧
          out = bandedEnc x ∧
          ∀ z ∈ out, z < 2 ^ w := by sorry
