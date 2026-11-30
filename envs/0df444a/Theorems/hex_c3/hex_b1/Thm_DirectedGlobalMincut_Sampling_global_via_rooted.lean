-- Prove2me | Theorems.hex_c3.hex_b1.Thm_DirectedGlobalMincut_Sampling_global_via_rooted
-- name    : DirectedGlobalMincut.Sampling.global_via_rooted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:13:20.996057+00:00
-- url     : https://prove2.me/theorems/c3b18562-1a51-4ddb-821b-f6edc5507b61
-- title:
--   Global minimum cut is the better of two rooted minimum cuts
-- statement:
--   Global minimum cut from two rooted minimum cuts.
--
--   Let $G=(V,E)$ be a directed graph with arc weights $w:E\to\mathbb R$, and fix a root $r\in V$. For $S\subseteq V$ write $w(\delta^-_G(S))$ for the total weight of the arcs of $G$ entering $S$. Let $G^{\mathrm{rev}}$ be the graph obtained by reversing every arc. Suppose
--
--   1. $S_1$ is a rooted minimum cut of $G$: $S_1\ne\emptyset$, $r\notin S_1$, and $w(\delta^-_G(S_1))\le w(\delta^-_G(U))$ for every non-empty $U$ with $r\notin U$;
--   2. $S_2$ is a rooted minimum cut of $G^{\mathrm{rev}}$ in the same sense.
--
--   Then the set
--   $$S=\begin{cases}S_1 & \text{if } w(\delta^-_G(S_1))\le w(\delta^-_{G^{\mathrm{rev}}}(S_2)),\\ V\setminus S_2 & \text{otherwise}\end{cases}$$
--   is a global minimum cut of $G$: $\emptyset\ne S\ne V$, and $w(\delta^-_G(S))\le w(\delta^-_G(U))$ for every $\emptyset\ne U\ne V$.
--
--   This is the reduction of directed global minimum cut to rooted minimum cut used throughout the paper: a global optimum either excludes $r$, or its complement is a rooted cut in the reversed graph.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, paragraph 'Rooted minimum cut', p. 2: 'Directed global mincut is the smaller of the rooted mincuts in G and its edge reversal, for any fixed r: a global optimum either excludes r, or its complement is a rooted cut in the reversed graph.' https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
namespace DirectedGlobalMincut.Sampling

theorem global_via_rooted {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (r : Fin n)
    (S₁ S₂ : Finset (Fin n)) (h₁ : IsRootedMinimum G w r S₁)
    (h₂ : IsRootedMinimum (reverseGraph G) w r S₂) :
    IsMinimumCut G w
      (if cutWeight G w S₁ ≤ cutWeight (reverseGraph G) w S₂ then S₁ else Finset.univ \ S₂) := by sorry

end DirectedGlobalMincut.Sampling
