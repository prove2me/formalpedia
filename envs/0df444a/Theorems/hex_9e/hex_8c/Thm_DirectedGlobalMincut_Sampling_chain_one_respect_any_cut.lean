-- Prove2me | Theorems.hex_9e.hex_8c.Thm_DirectedGlobalMincut_Sampling_chain_one_respect_any_cut
-- name    : DirectedGlobalMincut.Sampling.chain_one_respect_any_cut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:45:39.70574+00:00
-- url     : https://prove2.me/theorems/9e8c0d8c-52f6-565c-a87f-68f6acc6932f
-- title:
--   $\Pr[T_t$ 1-respects $S]\ge 2-(1-2^{-t})q(\delta^{in}(S))-2^{-t}|T_0\cap\delta^{in}(S)|$
-- statement:
--   The $t$-round marginal-contraction chain $1$-respects every rooted cut with an explicit probability.
--
--   Let $\kappa$ be a Marginal Contraction kernel: it maps every spanning $r$-arborescence $T$ to a distribution on spanning $r$-arborescences with
--   $$\mathbb E_{T'\sim\kappa(T)}[\mathbf 1_{T'}]\le\frac{\mathbf 1_T+q}{2}.$$
--   Start at an arborescence $T_0$ and let $T_t$ be the state after $t$ steps. Then for **every** rooted cut $S$ (nonempty, $r\notin S$),
--
--   $$\Pr\big[T_t\ 1\text{-respects } S\big]\ \ge\ 2-(1-2^{-t})\,q(\delta^{\mathrm{in}}(S))-2^{-t}\,|T_0\cap\delta^{\mathrm{in}}(S)| .$$
--
--   This is the quantitative core of the proof of Theorem 1.1, stated for an arbitrary cut. With $q(\delta^{\mathrm{in}}(S^*))<4/3$ and $2^t\ge16n$, the right side exceeds $1/2$. The bound also shows how the dependence on the starting tree decays geometrically in $t$.
--
--   **Formalization Note** The law of $T_t$ is the $t$-fold iterate of $\mu\mapsto\mu\gg\!=\kappa$ from the point mass at $T_0$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: 'p_t := E[1_{T_t}] <= (1-2^{-t}) q + 2^{-t} 1_{T_0}' and 'E[X] >= 2 - Pr[X = 1]', combined for an arbitrary rooted cut S; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem chain_one_respect_any_cut {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (S : Finset (Fin n))
    (hS : IsRootedCut r S) :
    2 - (1 - (2 : ℝ)⁻¹ ^ t) * ∑ e ∈ G.enteringArcs S, q e -
        (2 : ℝ)⁻¹ ^ t * ((T₀ ∩ G.enteringArcs S).card : ℝ) ≤
      ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
        (if OneRespects G T S then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling
