-- Prove2me | Theorems.hex_5f.hex_3b.Thm_DirectedGlobalMincut_Sampling_min_cut_reverse_complement
-- name    : DirectedGlobalMincut.Sampling.min_cut_reverse_complement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:37:36.182528+00:00
-- url     : https://prove2.me/theorems/5f3b2aca-7c29-5c61-af4f-a6b4a7fb7a45
-- title:
--   Cuts of $G^{\mathrm{rev}}$ are complements of cuts of $G$, with equal weight
-- statement:
--   Complementation identifies the cuts of a digraph and of its reverse.
--
--   Let $G=(V,E)$ be a digraph with real arc weights $w$, and let $G^{\mathrm{rev}}$ be the digraph obtained by reversing every arc. For every $U\subseteq V$:
--
--   1. $w(\delta^-_{G^{\mathrm{rev}}}(U))=w(\delta^-_G(V\setminus U))$;
--   2. $U$ is a cut ($\emptyset\ne U\subsetneq V$) if and only if $V\setminus U$ is;
--   3. $U$ is a global minimum cut of $G^{\mathrm{rev}}$ if and only if $V\setminus U$ is a global minimum cut of $G$.
--
--   An arc enters $U$ in $G^{\mathrm{rev}}$ exactly when it enters $V\setminus U$ in $G$. This is the duality behind the second case of Theorem 1.1. A global minimum cut $S$ of $G$ containing the root $r$ becomes the cut $V\setminus S$ of $G^{\mathrm{rev}}$, which avoids $r$ and has the same weight. Hence it can be found by sampling arborescences of $G^{\mathrm{rev}}$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3: a global minimum cut containing r corresponds to a rooted cut of the reverse graph); complementation duality between cuts of G and of its reverse; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem min_cut_reverse_complement {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (U : Finset (Fin n)) :
    cutWeight (reverseGraph G) w U = cutWeight G w (Finset.univ \ U) ∧
    (IsCut U ↔ IsCut (Finset.univ \ U)) ∧
    (IsMinimumCut (reverseGraph G) w U ↔ IsMinimumCut G w (Finset.univ \ U)) := by sorry

end DirectedGlobalMincut.Sampling
