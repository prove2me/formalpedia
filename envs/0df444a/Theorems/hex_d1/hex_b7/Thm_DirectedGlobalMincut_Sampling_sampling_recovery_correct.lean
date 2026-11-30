-- Prove2me | Theorems.hex_d1.hex_b7.Thm_DirectedGlobalMincut_Sampling_sampling_recovery_correct
-- name    : DirectedGlobalMincut.Sampling.sampling_recovery_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:04:04.632393+00:00
-- url     : https://prove2.me/theorems/d1b72b7d-45d6-4a05-a49a-6662528ccca6
-- title:
--   Sampling + cut recovery returns a rooted mincut except with probability $2^{-R}$
-- statement:
--   Correctness of sampling followed by cut recovery (the probabilistic core of Theorem 1.1).
--
--   Let $G=(V,E)$ be a directed graph on $n$ vertices with root $r$ and nonnegative integer weights $w$. Let $k\ge1$ be the rooted min-cut value: every rooted cut has $w(\delta^-(S))\ge k$, and some rooted cut $U$ has $w(\delta^-(U))=k$. Let $L$ satisfy $L\le k<\tfrac43L$ and let $2^t\ge16n$.
--
--   Let $\mathrm{rec}$ be any cut-recovery map with the guarantee of Theorem 2.1:
--
--   1. for every spanning $r$-arborescence $T$, $\mathrm{rec}(T)$ is a rooted cut;
--   2. if $T$ 1-respects some rooted minimum cut, then $\mathrm{rec}(T)$ is a rooted minimum cut.
--
--   Then there is a distribution $\mu$ on spanning $r$-arborescences (the law of the tree after $t$ rounds of marginal contraction) with the following property. Draw $T_1,\dots,T_R$ independently from $\mu$. The probability that some minimum-weight candidate $\mathrm{rec}(T_{i_0})$, i.e. one with $w(\delta^-(\mathrm{rec}(T_{i_0})))\le w(\delta^-(\mathrm{rec}(T_i)))$ for all $i$, fails to be a rooted minimum cut is at most
--
--   $$2^{-R}.$$
--
--   With $R=\lceil a\log_2 n\rceil$ the algorithm "sample $R$ trees, recover a cut from each, return the cheapest" outputs a rooted minimum cut with probability at least $1-n^{-a}$. This is the correctness argument of Theorem 1.1, with the running-time analysis left out.
--
--   **Formalization Note** The $R$-fold product law is written as a sum over tuples $x:\mathrm{Fin}\,R\to$ arc sets with weight $\prod_i\mu(x_i)$; the bad event is the indicator inside the sum.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Proof of Theorem 1.1, p. 3: 'Repeat the above independently O(log n) times. Recover a cut from every final tree using Theorem 2.1 and return the minimum candidate. With high probability, one tree 1-respects S*, so the returned cut is a rooted mincut.' https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical
namespace DirectedGlobalMincut.Sampling

theorem sampling_recovery_correct {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ) (k : ℕ) (hk : 1 ≤ k)
    (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e)
    (U : Finset (Fin n)) (hU : IsRootedCut r U) (hUk : ∑ e ∈ G.enteringArcs U, w e = k)
    (L : ℝ) (hL0 : 0 < L) (hLk : L ≤ k) (hkL : (k : ℝ) < 4 / 3 * L)
    (t : ℕ) (ht : 16 * n ≤ 2 ^ t) (R : ℕ) (rec : Finset (Fin m) → Finset (Fin n))
    (hrec1 : ∀ T, IsTree G r T → IsRootedCut r (rec T))
    (hrec2 : ∀ T, IsTree G r T →
      (∃ V, IsRootedMinimum G (fun e => (w e : ℝ)) r V ∧ OneRespects G T V) →
      IsRootedMinimum G (fun e => (w e : ℝ)) r (rec T)) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∑ x : Fin R → Finset (Fin m), (∏ i, (μ (x i)).toReal) *
        (if ∀ i0, (∀ i, cutWeight G (fun e => (w e : ℝ)) (rec (x i0)) ≤
            cutWeight G (fun e => (w e : ℝ)) (rec (x i))) →
            IsRootedMinimum G (fun e => (w e : ℝ)) r (rec (x i0)) then 0 else 1) ≤
        (1 / 2) ^ R := by sorry

end DirectedGlobalMincut.Sampling
