-- Prove2me | Theorems.hex_9d.hex_04.Thm_PACSurvey_theorem_4
-- name    : PACSurvey.theorem_4
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T08:04:56.664748+00:00
-- url     : https://prove2.me/theorems/9d042143-297b-5590-adfc-3878fd208282
-- title:
--   Theorem 4 (Ehrenfeucht–Haussler) — size-s decision trees are PAC learnable as ⌊log₂ s⌋-decision lists (Blum's rank observation)
-- statement:
--   **Theorem 4 (Ehrenfeucht–Haussler), via Blum's rank observation: size-$s$ decision trees are PAC learnable as $\lfloor\log_2 s\rfloor$-decision lists.**
--
--   A decision tree over $x_1,\dots,x_n$ is a rooted full binary tree whose internal nodes query a variable and whose leaves carry a bit; a *size-$s$* tree has at most $s$ leaves. (In the Atlas encoding `Atlas500.B.BT`, a full binary tree with $\ell$ leaves has $2\ell-1$ nodes, so "at most $s$ leaves" is `T.nodes + 1 ≤ 2 * s`.) The *rank* (Ehrenfeucht–Haussler) of a leaf is $0$; a node with subtrees $T_0,T_1$ has rank $\max(\mathrm{rank}\,T_0,\mathrm{rank}\,T_1)$ if these differ and $\mathrm{rank}\,T_0+1$ if they are equal. A $k$-decision list is a list of (conjunction of $k$ literals, bit) items with a default bit, evaluated at the first satisfied conjunction (Kearns–Vazirani §2.4, `ComputationalLearning.DecisionList`).
--
--   Let $n\ge1$, let $T$ be a decision tree with at most $s$ leaves computing $f$, and put $k=\lfloor\log_2 s\rfloor$, $M=(2n)^k$ (the number of $k$-literal conditions). Then:
--
--   1. **(Rank and Blum's observation.)** $f$ is computed by a $k$-decision list. (A size-$s$ tree has rank $\le\log_2 s$, and every rank-$r$ tree is an $r$-decision list.)
--   2. **(The greedy algorithm never fails.)** On every sample labeled by $f$, every partial run of Rivest's greedy $k$-decision-list algorithm with examples remaining can be extended by a useful condition.
--   3. **(Consistency.)** Every complete output of the greedy algorithm is consistent with its sample.
--   4. **(PAC guarantee.)** For every distribution $D$ on $\{0,1\}^n$, $0<\varepsilon\le1$, $0<\delta<1$ and every sample size
--   $$m\;\ge\;\frac1\varepsilon\Bigl(\ln\bigl(2(2M+1)^M\bigr)+\ln\frac1\delta\Bigr),$$
--   the probability over $m$ i.i.d. examples from $D$ labeled by $f$ that some output of the greedy algorithm has error greater than $\varepsilon$ is at most $\delta$.
--
--   Since $M=(2n)^{\lfloor\log_2 s\rfloor}=n^{O(\log s)}$, both the sample size and the greedy algorithm's running time (polynomial in $m$ and $M$) are $n^{O(\log s)}$; this is the quasi-polynomial bound of Theorem 4. The statement is in the sample-complexity form of the Kearns–Vazirani framework used by `ComputationalLearning.decision_lists_pac_learnable` (Theorem 2.3); as there, running time itself is not formalized.
-- source:
--   Rocco A. Servedio, "The Probably Approximately Correct Learning Model in Computational Learning Theory", arXiv:2511.08791v1 (2025), Section 3.1, subsection "Greedy approaches for decision lists and decision trees": Theorem 4 (Ehrenfeucht and Haussler: size-s decision trees, i.e. s-leaf full binary trees, are distribution-free PAC learnable in time n^{O(log s)}), together with the rank definition given there, the remark that any size-s decision tree has rank at most log(s), and Blum's observation that any rank-r decision tree is an r-decision list, so Rivest's k-decision-list algorithm (Theorem 3) with k = log(s) recovers Theorem 4. Original papers: A. Ehrenfeucht and D. Haussler, Learning decision trees from random examples, Information and Computation 82(3):231-246, 1989; A. Blum, Rank-r decision trees are a subclass of r-decision lists, Information Processing Letters 42:183-185, 1992. Stated in the sample-complexity form of the Kearns-Vazirani framework (Definitions.Def_ComputationalLearning_PAC/Occam), with the decision-list learner and its sample bound exactly as in ComputationalLearning.decision_lists_pac_learnable (Kearns and Vazirani Theorem 2.3); size is measured in leaves as in the source (T.nodes + 1 <= 2s for the Atlas tree type), log is floor(log2), and the n^{O(log s)} running time is not formalized.

import Definitions.hex_45.hex_56.Def_TCS500_B_Learning
import Definitions.hex_23.hex_f1.Def_ComputationalLearning_Occam
open MeasureTheory ComputationalLearning

theorem PACSurvey.theorem_4 {n s : ℕ} (hn : 0 < n)
    (T : Atlas500.B.BT n) (hT : T.nodes + 1 ≤ 2 * s)
    (D : Measure (Cube (Fin n))) [IsProbabilityMeasure D] {ε δ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) (m : ℕ)
    (hm : 1 / ε * (Real.log (2 * (2 * ((2 * n : ℝ) ^ Nat.log 2 s) + 1) ^ ((2 * n) ^ Nat.log 2 s))
      + Real.log (1 / δ)) ≤ m) :
    (∃ L : DecisionList n (Nat.log 2 s), ∀ x, evalDL L x = T.predict x) ∧
    (∀ S : Fin m → Cube (Fin n) × Bool, IsLabeledBy (fun x => T.predict x) S →
      ∀ (steps : List (Condition n (Nat.log 2 s) × Bool)) (R : Finset (Fin m)),
        IsGreedyPrefix S steps R → R.Nonempty →
          ∃ (c : Condition n (Nat.log 2 s)) (b : Bool), IsUseful S R c b) ∧
    (∀ (S : Fin m → Cube (Fin n) × Bool) (L : DecisionList n (Nat.log 2 s)),
      IsGreedyOutput S L → IsConsistent (evalDL L) S) ∧
    sampleLaw D (fun x => T.predict x) m
      {S | ∃ L : DecisionList n (Nat.log 2 s), IsGreedyOutput S L ∧
        ε < errorOf D (fun x => T.predict x) (evalDL L)} ≤ ENNReal.ofReal δ := by sorry
