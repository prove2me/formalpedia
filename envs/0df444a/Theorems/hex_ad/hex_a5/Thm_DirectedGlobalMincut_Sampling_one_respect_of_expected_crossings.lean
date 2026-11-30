-- Prove2me | Theorems.hex_ad.hex_a5.Thm_DirectedGlobalMincut_Sampling_one_respect_of_expected_crossings
-- name    : DirectedGlobalMincut.Sampling.one_respect_of_expected_crossings
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:24:26.749224+00:00
-- url     : https://prove2.me/theorems/ada531d4-0db1-4fa1-b556-e22aaf90a10e
-- title:
--   $\Pr[|T\cap\delta^-(S)|=1]\ge 2-\mathbb E|T\cap\delta^-(S)|$
-- statement:
--   Few expected crossings force a 1-respecting tree.
--
--   Let $\mu$ be a probability distribution on spanning $r$-arborescences of $G$, and let $S$ be a rooted cut. Let $X=|T\cap\delta^-(S)|$ for $T\sim\mu$. Then
--
--   $$\Pr_\mu[X=1]\ \ge\ 2-\mathbb E_\mu[X].$$
--
--   In particular, if the expected number of crossings is at most $\alpha<2$, then $T$ 1-respects $S$ with probability at least $2-\alpha$. This is the observation behind sampling from an $\alpha$-approximate arborescence packing (p. 2), and the final step $\mathbb E[X]<3/2\Rightarrow\Pr[X=1]>1/2$ in the proof of Theorem 1.1 (p. 3). It uses that every arborescence crosses every rooted cut at least once, so $X\ge2-\mathbf 1[X=1]$ pointwise.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, paragraph 'Previous approach: Sampling once from arborescence packing', p. 2: 'sampling a tree from the packing gives expected crossings at most alpha, hence probability at least 2 - alpha of being 1-respecting'; also p. 3 'Since X >= 1 is an integer, E[X] >= 2 - Pr[X = 1]'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical
namespace DirectedGlobalMincut.Sampling

theorem one_respect_of_expected_crossings {n m : ℕ} (G : Graph n m) (r : Fin n)
    (μ : PMF (Finset (Fin m))) (hμ : ∀ T ∈ μ.support, IsTree G r T)
    (S : Finset (Fin n)) (hS : IsRootedCut r S) :
    2 - ∑ T, (μ T).toReal * ((T ∩ G.enteringArcs S).card : ℝ) ≤
      ∑ T, (μ T).toReal * (if OneRespects G T S then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling
