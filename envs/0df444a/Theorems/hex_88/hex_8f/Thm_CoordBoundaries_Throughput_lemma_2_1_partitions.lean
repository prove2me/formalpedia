-- Prove2me | Theorems.hex_88.hex_8f.Thm_CoordBoundaries_Throughput_lemma_2_1_partitions
-- name    : CoordBoundaries.Throughput.lemma_2_1_partitions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:04:27.423297+00:00
-- url     : https://prove2.me/theorems/888f4bf7-a1f7-50f8-9060-4efa9cadc8c9
-- title:
--   Lemma 2.1 (existence part): few candidate partitions, one of which certifies a near-optimal schedule
-- statement:
--   Fix the number of machines $m\ge1$ and an accuracy parameter $\eta=1/q$ with $q\ge100$. There is a positive integer $K_0$, depending only on $m$ and $q$, with the following property. Put $\Gamma=2K_0q^7$.
--
--   Let $I$ be a valid instance of unweighted non-preemptive throughput maximization on $m$ identical machines, and let $\Delta\ge1$ be an integer such that
--
--   $$5K_0\,\Delta\,\Gamma^{q}\ \le\ \mathrm{OPT}(I).$$
--
--   Then there is a list $\mathcal C$ of pairs $(\mathcal P,K)$, each consisting of a partition $\mathcal P$ of the time horizon $[0,T)$ into blocks and a configuration-size cap $K$, such that:
--
--   1. $|\mathcal C|\le q$;
--   2. every cap satisfies $1\le K\le \Delta\,\Gamma^{q}$;
--   3. some pair $(\mathcal P,K)\in\mathcal C$ certifies a schedule $O$ of $I$ with parameters $(q,\Delta,K)$, in the sense of `Partition.Certifies`: $O$ is near-optimal, each block of $\mathcal P$ contains at most $K$ jobs of $O$, and the boundary-density conditions of Lemma 2.1 hold.
--
--   This is the structural (existence) content of Lemma 2.1 of Tong–Xu. The candidate partitions come from the elementary block decomposition of Chuzhoy–Ostrovsky–Rabani on the line $[0,mT)$, merged modulo $T$ as in Lemma 27 of Agrawal et al., and then coarsened into $q$ levels as in Appendix A.
--
--   **Formalization Note** The algorithmic and running-time parts of the milestone `lemma_2_1` are not included; this statement only asserts that such a candidate list exists.
-- source:
--   Tong–Xu, Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization, Lemma 2.1 (p. 9) and Appendix A

import Mathlib
import Definitions.hex_e0.hex_79.Def_CoordBoundaries_Throughput_Partition

open Classical CongruencyTU

namespace CoordBoundaries.Throughput

theorem lemma_2_1_partitions :
    ∀ m : ℕ, 1 ≤ m → ∀ q : ℕ, 100 ≤ q → ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ I : Instance, I.Valid → I.m = m →
      ∀ Δ : ℕ, 1 ≤ Δ → 5 * K₀ * Δ * (2 * K₀ * q ^ 7) ^ q ≤ OPT I →
        ∃ cs : List (Partition I.T × ℕ), cs.length ≤ q ∧
          (∀ cd ∈ cs, 1 ≤ cd.2 ∧ cd.2 ≤ Δ * (2 * K₀ * q ^ 7) ^ q) ∧
          ∃ cd ∈ cs, ∃ O : Sched I, cd.1.Certifies q Δ cd.2 O := by sorry

end CoordBoundaries.Throughput
