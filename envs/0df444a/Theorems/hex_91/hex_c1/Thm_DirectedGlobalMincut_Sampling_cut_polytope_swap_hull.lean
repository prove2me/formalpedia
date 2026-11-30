-- Prove2me | Theorems.hex_91.hex_c1.Thm_DirectedGlobalMincut_Sampling_cut_polytope_swap_hull
-- name    : DirectedGlobalMincut.Sampling.cut_polytope_swap_hull
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:52:35.131158+00:00
-- url     : https://prove2.me/theorems/91c1b64d-e3de-578e-bb07-d9db0e8fb196
-- title:
--   The cut polytope of Lemma 3.1 is the convex hull of swap structures
-- statement:
--   The fractional points targeted by Lemma 3.1 are exactly the convex combinations of swap structures.
--
--   Let $G=(V,E)$ be a digraph with root $r$, and let $T$ be a spanning $r$-arborescence. Call an arc set $R\subseteq E$ a *swap structure* for $T$ if
--
--   1. no arc of $R$ enters $r$ and every $v\ne r$ is the head of exactly one arc of $R$;
--   2. there is a bijection $\sigma:T\to R$ with $f\in P_T(\sigma(f))$ for every $f\in T$, where $P_T(e)$ is the fundamental path of $e$ in $T$.
--
--   For $h\in\mathbb R^E$ the following are equivalent:
--
--   - $h\ge0$, $h(E)=n-1$, and $(\mathbf 1_T+h)(\delta^-(S))\ge2$ for every rooted cut $S$ (nonempty $S\subseteq V\setminus\{r\}$);
--   - $h=\sum_i w_i\mathbf 1_{R_i}$ is a convex combination of incidence vectors of swap structures $R_i$.
--
--   In other words, the polytope
--   $$P_T=\{h\ge0:\ h(E)=n-1,\ (\mathbf 1_T+h)(\delta^-(S))\ge2\ \text{for all rooted } S\}$$
--   is the convex hull of the swap structures of $T$. Conditions (b) and (c) of Lemma 3.1 describe $P_T$ for a fixed $T$. The theorem says its vertices are integral, and that they are the integral solutions given by `lemma_3_1_integral_characterization`. This is why flow rounding (Theorem 4.4) can produce an integral solution from a fractional one.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 3.1 (b)-(c), p. 3, Claim 4.1 (p. 6) and the Hall/perfect-matching argument of Claim 4.2 (p. 7): the fractional points satisfying Lemma 3.1 (b)-(c) are exactly the convex combinations of swap structures (arc sets R with in-degree one admitting a perfect matching to T along fundamental paths); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

namespace DirectedGlobalMincut.Sampling

theorem cut_polytope_swap_hull {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (h : Fin m → ℝ) :
    ((∀ e, 0 ≤ h e) ∧ ∑ e, h e = (n : ℝ) - 1 ∧
      ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) ↔
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (R : ι → Finset (Fin m))
      (σ : ι → {f // f ∈ T} → Fin m),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, 0 < w i → R i ⊆ G.arcs ∧ (∀ a ∈ R i, G.head a ≠ r) ∧
        (∀ v, v ≠ r → ∃! a, a ∈ R i ∧ G.head a = v) ∧ Function.Injective (σ i) ∧
        (∀ e ∈ R i, ∃ f, σ i f = e) ∧ (∀ f, σ i f ∈ R i ∧ f.1 ∈ pathEdges G T (σ i f))) ∧
      ∀ e, h e = ∑ i, w i * incidence (R i) e := by sorry

end DirectedGlobalMincut.Sampling
