-- Prove2me | Theorems.hex_83.hex_20.Thm_DirectedGlobalMincut_Sampling_mixture_one_respects_near_min
-- name    : DirectedGlobalMincut.Sampling.mixture_one_respects_near_min
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:12:57.506867+00:00
-- url     : https://prove2.me/theorems/8320707d-b7e0-5dc0-9d6e-0facc2fc17a0
-- title:
--   One tree distribution $1$-respects every rooted cut with $x(\delta^{in}(S))<4/3$ w.p. $>1/2$
-- statement:
--   A single tree distribution that $1$-respects every near-minimum rooted cut.
--
--   Let $T_0$ be a spanning $r$-arborescence of $G$ with $n$ vertices, let $x$ lie in the arborescence polytope $\mathcal A_r=\operatorname{conv}\{\mathbf 1_R:\ R\text{ a spanning } r\text{-arborescence}\}$, and let $t$ satisfy $2^t\ge16n$. Then there is a finite probability distribution $(c_i,U_i)_{i\le k}$ on spanning $r$-arborescences such that, for **every** rooted cut $S$ (nonempty, $r\notin S$) with
--   $$x\big(\delta^{\mathrm{in}}(S)\big)=\sum_{e\in\delta^{\mathrm{in}}(S)}x_e<\tfrac43,$$
--   the tree $U$ drawn from it $1$-respects $S$ (exactly one tree arc enters $S$) with probability greater than $1/2$:
--   $$\sum_{i}c_i\,[\,|U_i\cap\delta^{\mathrm{in}}(S)|=1\,]>\tfrac12 .$$
--
--   This is the probabilistic guarantee of Theorem 2.1, obtained by running $t$ rounds of Marginal Contraction (Lemma 2.2) from $T_0$. The distribution does not depend on $S$, so a single sample $1$-respects each fixed near-minimum rooted cut with probability above $1/2$, which is what the recovery step of the algorithm needs.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, Theorem 2.1 and its proof from Lemma 2.2, p. 3: after t = O(log n) rounds, T_t 1-respects any rooted cut S with q(delta^in(S)) < 4/3 with probability > 1/2; here one finite mixture works simultaneously for all such S; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem mixture_one_respects_near_min {n m : ℕ} (G : Graph n m) (r : Fin n) (T₀ : Finset (Fin m))
    (hT₀ : IsTree G r T₀) (x : Fin m → ℝ) (hx : x ∈ arborescencePolytope G r) (t : ℕ)
    (ht : 16 * n ≤ 2 ^ t) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, x e < 4 / 3 →
        1 / 2 < ∑ i, c i * (if OneRespects G (U i) S then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling
