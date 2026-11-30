-- Prove2me | Theorems.hex_8f.hex_b3.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_mass_iff
-- name    : DirectedGlobalMincut.Sampling.arborescence_polytope_mass_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:43:00.71634+00:00
-- url     : https://prove2.me/theorems/8fb3b757-fb6a-55f4-811d-b6ef2e032849
-- title:
--   $\mathcal A_r=\{x\ge0: x(E)=n-1,\ x(\delta^-(S))\ge1\}$
-- statement:
--   A description of the arborescence polytope by total mass and rooted cuts.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with root $r$, and let $\mathcal A_r=\operatorname{conv}\{\mathbf 1_T: T\text{ a spanning } r\text{-arborescence}\}$. For $x\in\mathbb R^E$,
--   $$x\in\mathcal A_r\iff x\ge0,\quad x(E)=n-1,\quad x(\delta^-(S))\ge1\ \text{ for every nonempty } S\subseteq V\setminus\{r\} .$$
--
--   Compared with Edmonds' description (`arborescence_polytope_iff`), the in-degree equations $x(\delta^-(v))=[v\ne r]$ are replaced by the single equation $x(E)=n-1$. The two descriptions agree because the singleton cuts force every in-degree to be at least $1$ off the root, and the total mass then leaves no slack.
--
--   This explains the remark after Claim 4.1 on p. 6. The fractional flow $h$ of Section 4 always has $h\ge0$ and $h(E)=n-1$. So $h(\delta^-(S))\ge1$ for all rooted cuts would mean exactly $h\in\mathcal A_r$, and one could then sample directly from $h$ with $\mathbb E[\mathbf 1_{T'}]=h\le q$. Figure 2 (`demand_flow_not_fractional_arborescence`) shows that this fails in general.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, p. 6, remark after Claim 4.1 ('If we were able to show that h(delta^-(S)) >= 1 for any non-empty root-excluding set S, we could use it to significantly strengthen Lemma 2.2'): a vector h >= 0 with h(E) = n-1 and h(delta^-(S)) >= 1 for all rooted cuts is exactly a point of A_r (definition of A_r, p. 2; Edmonds [Edm73]); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem arborescence_polytope_mass_iff {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ) :
    x ∈ arborescencePolytope G r ↔
      (∀ e, 0 ≤ x e) ∧ ∑ e, x e = (n : ℝ) - 1 ∧
        ∀ S, IsRootedCut r S → 1 ≤ ∑ e ∈ G.enteringArcs S, x e := by sorry

end DirectedGlobalMincut.Sampling
