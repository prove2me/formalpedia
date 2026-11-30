-- Prove2me | Theorems.hex_9e.hex_ef.Thm_DirectedGlobalMincut_Sampling_assignment_flow
-- name    : DirectedGlobalMincut.Sampling.assignment_flow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:49:39.275057+00:00
-- url     : https://prove2.me/theorems/9eeffe20-2db3-4619-b043-4137825a274a
-- title:
--   A legal bijection $\sigma: T\to R$ onto an in-degree-one arc set gives an integral flow in $H_T$ projecting to $\mathbf 1_R$
-- statement:
--   Integral flows in $H_T$ from swap assignments.
--
--   Let $T$ be a set of arcs of $G$, and let $R\subseteq E(G)$ be an arc set in which no arc enters the root $r$ and every other vertex is entered by exactly one arc. Suppose $\sigma\colon T\to R$ is a bijection such that every tree arc lies on the fundamental path of its image:
--
--   $$f\in P_T(\sigma(f))\qquad\text{for all } f\in T .$$
--
--   Then the auxiliary network $H_T$ of Section 4.1 carries a $\{0,1\}$-valued flow $g$ routing the demand $d$ (capacities ignored) whose projection is the indicator of $R$:
--
--   $$g|_E=\mathbf 1_R .$$
--
--   The flow sends one unit along $s_v\to y_e$ for the arc $e\in R$ entering $v$, and along $y_{\sigma(f)}\to t_f$ for each $f\in T$.
--
--   In the source, this is the step of Claim 4.2 for an $r$-arborescence $R$, where $\sigma$ comes from the perfect matching of Figure 3. The statement needs neither that $R$ is an arborescence nor that $T$ is a tree. With $R$ a union of directed cycles, averaging two such flows gives the example of Figure 2.
--
--   **Formalization Note** `pathEdges G T e` is the published fundamental path $P_T(e)$. The capacity bound is not part of `DemandFlow`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Claim 4.2, pp. 7-8 and Figure 3 (a perfect matching between T and R gives the integral flow g_R with g_R|_E = 1_R), generalized from r-arborescences R to arbitrary in-degree-one arc sets, as used for Figure 2, p. 7; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
namespace DirectedGlobalMincut.Sampling

theorem assignment_flow {n m : ℕ} (G : Graph n m) (r : Fin n) (T R : Finset (Fin m))
    (hsub : R ⊆ G.arcs) (hroot : ∀ a ∈ R, G.head a ≠ r)
    (huniq : ∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v)
    (σ : {f // f ∈ T} → Fin m) (hσ : Function.Injective σ) (hsurj : ∀ e ∈ R, ∃ f, σ f = e)
    (hmem : ∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) (q : Fin m → ℝ) :
    ∃ g : WarmNode r T × WarmNode r T → ℝ, DemandFlow (warmNetwork G r T q) g ∧
      warmProjection G r T g = incidence R ∧ ∀ a, g a = 0 ∨ g a = 1 := by sorry

end DirectedGlobalMincut.Sampling
