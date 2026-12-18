-- Prove2me | Theorems.hex_c4.hex_72.Thm_CarbonPricingTraffic_lemma_3_3
-- name    : CarbonPricingTraffic.lemma_3_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:59:51.688595+00:00
-- url     : https://prove2.me/theorems/c4724541-666d-5939-918c-156d1ec3ff18
-- title:
--   Lemma 3.3 (reduction): Wardrop equilibria of the Bimatrix network are Nash equilibria
-- statement:
--   Let $n\ge1$ and let $A,B\in\mathbb R^{n\times n}$ be the cost matrices of a two-player Bimatrix game, in which both players minimize cost. A mixed strategy is a vector of the standard simplex $\Delta_n=\{x\in\mathbb R^n_{\ge0}:\sum_k x_k=1\}$. The players' costs at a profile $(x,y)$ are $x^\top A y$ and $x^\top B y$.
--
--   Build a network with two nodes $s,t$ and two commodities $I=\{1,2\}$ of demand $d_1=d_2=1$. For every pure strategy $k\in[n]$ there is a parallel edge $e_k$ from $s$ to $t$, so each commodity's path set is $[n]$, and a feasible flow is exactly a pair $(x,y)\in\Delta_n\times\Delta_n$. The linear, nonseparable travel times are
--   $$
--   \tau_{1,k}(x,y)=\sum_{l\in[n]}A_{k,l}\,y_l,\qquad \tau_{2,l}(x,y)=\sum_{k\in[n]}x_k\,B_{k,l}.
--   $$
--
--   **Claim (proof of Lemma 3.3).** For $(x^*,y^*)\in\Delta_n\times\Delta_n$, the flow $(x^*,y^*)$ is a Wardrop equilibrium of this network if and only if it is a mixed Nash equilibrium of the Bimatrix game:
--   $$
--   (x^*)^\top A\,y^*\le x^\top A\,y^*\quad\text{and}\quad (x^*)^\top B\,y^*\le (x^*)^\top B\,y\qquad\text{for all }x,y\in\Delta_n.
--   $$
--
--   This equivalence is the correctness of the polynomial reduction from Bimatrix (PPAD-complete by Chen, Deng and Teng) to computing a Wardrop equilibrium. It shows that computing an equilibrium is PPAD-hard already for linear travel times on two commodities and parallel edges.
--
--   **Formalization Note.** The commodities are `Fin 2` (index `0` is player 1). A flow is a function on commodity–path pairs, and the profile $(x,y)$ is the flow `fun ip => if ip.1 = 0 then x ip.2 else y ip.2`. Mixed strategies are Mathlib's `stdSimplex ℝ (Fin n)`. The bilinear forms are written with `Matrix.mulVec`, `Matrix.vecMul` and `dotProduct`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 3.3 and its proof, pp. 17-18

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Lemma 3.3, reduction step** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, proof of Lemma 3.3, pp. 17-18). For a cost-minimization
Bimatrix instance `A, B ∈ ℝ^{n×n}`, build the network with two commodities of demand 1, each with
`n` parallel edges, with linear travel times `τ_{1,k}(x,y) = ∑_l A_{k,l} y_l` and
`τ_{2,l}(x,y) = ∑_k x_k B_{k,l}`. A profile of mixed strategies `(x, y)` is a Wardrop equilibrium of
this network if and only if it is a mixed Nash equilibrium of the Bimatrix game. -/
theorem lemma_3_3 (n : ℕ) [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ)
    (hx : x ∈ stdSimplex ℝ (Fin n)) (hy : y ∈ stdSimplex ℝ (Fin n)) :
    let N : Inst := { I := Fin 2, P := fun _ => Fin n, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun z ip =>
      if ip.1 = 0 then ∑ l, A ip.2 l * z ⟨1, l⟩ else ∑ k, z ⟨0, k⟩ * B k ip.2
    N.IsWardrop τ (fun ip => if ip.1 = 0 then x ip.2 else y ip.2) ↔
      (∀ x' ∈ stdSimplex ℝ (Fin n), x ⬝ᵥ (A.mulVec y) ≤ x' ⬝ᵥ (A.mulVec y)) ∧
      (∀ y' ∈ stdSimplex ℝ (Fin n), (Matrix.vecMul x B) ⬝ᵥ y ≤ (Matrix.vecMul x B) ⬝ᵥ y') := by sorry

end CarbonPricingTraffic
