-- Prove2me | Theorems.hex_6b.hex_b6.Thm_DirectedGlobalMincut_Sampling_integral_flow_assignment
-- name    : DirectedGlobalMincut.Sampling.integral_flow_assignment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:35:34.088388+00:00
-- url     : https://prove2.me/theorems/6bb674f7-1e6f-543e-862b-5599e83641f5
-- title:
--   Every $\{0,1\}$ demand flow in $H_T$ is a swap assignment $\sigma: T\to R$ onto an in-degree-one arc set
-- statement:
--   Integral demand flows in $H_T$ are exactly swap assignments.
--
--   Let $g$ be a $\{0,1\}$-valued flow in the auxiliary network $H_T$ of Section 4.1 routing the demand $d$. Then there are an arc set $R\subseteq E(G)$ and a map $\sigma\colon T\to E(G)$ with the following properties.
--
--   1. No arc of $R$ enters $r$, and every non-root vertex is entered by exactly one arc of $R$.
--   2. $\sigma$ is a bijection from $T$ onto $R$.
--   3. Every tree arc lies on the fundamental path of its image: $f\in P_T(\sigma(f))$.
--   4. The projection of $g$ is the indicator of $R$:
--   $$g|_E=\mathbf 1_R .$$
--
--   Here $\sigma(f)$ is the unique edge node sending its unit to the sink $t_f$, i.e. the arc that substitutes for $f$ in the swap interpretation of $H_T$. This is the converse of `assignment_flow`; together they characterize integral demand flows of $H_T$ by pairs $(R,\sigma)$. With $R$ an arborescence this is the setting of Claim 4.2 and Figure 3.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.1, p. 6 ('the amount of flow from y_e to t_f represents a fraction that e substitutes for f'; swap interpretation) and the integral flows g_R of Claim 4.2 / Figure 3; converse of the assignment construction; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
open Classical
namespace DirectedGlobalMincut.Sampling

theorem integral_flow_assignment {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (q : Fin m → ℝ) (g : (WarmNode r T × WarmNode r T) → ℝ)
    (hg : DemandFlow (warmNetwork G r T q) g) (hint : ∀ a, g a = 0 ∨ g a = 1) :
    ∃ (R : Finset (Fin m)) (σ : {f // f ∈ T} → Fin m),
      R ⊆ G.arcs ∧ (∀ a ∈ R, G.head a ≠ r) ∧ (∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v) ∧
      Function.Injective σ ∧ (∀ e ∈ R, ∃ f, σ f = e) ∧
      (∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) ∧
      warmProjection G r T g = incidence R := by sorry

end DirectedGlobalMincut.Sampling
