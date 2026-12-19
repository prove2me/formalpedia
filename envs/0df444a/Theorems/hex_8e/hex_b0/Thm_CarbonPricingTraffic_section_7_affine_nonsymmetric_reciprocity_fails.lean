-- Prove2me | Theorems.hex_8e.hex_b0.Thm_CarbonPricingTraffic_section_7_affine_nonsymmetric_reciprocity_fails
-- name    : CarbonPricingTraffic.section_7_affine_nonsymmetric_reciprocity_fails
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:36:05.209706+00:00
-- url     : https://prove2.me/theorems/8eb00234-acd5-55b0-bd29-a6fd61a4d339
-- title:
--   Non-symmetric positive definite affine travel times: cross-price reciprocity fails
-- statement:
--   For symmetric affine travel times, the response of equilibrium emissions to price steps is reciprocal: a step on pollutant $k$ moves pollutant $j$ exactly as much as the same step on $j$ moves $k$. This example shows that the symmetry of the travel-time matrix is essential, even when the matrix is positive definite.
--
--   Consider two commodities $i \in \{0, 1\}$, each with demand $1$ and two parallel paths $(i,0)$ and $(i,1)$. The travel times are affine, $\tau(x) = A x$, with
--   $$
--   \tau_{(0,0)}(x) = x_{(0,0)} + x_{(1,0)}, \qquad \tau_p(x) = x_p \ \text{ for the other three paths}.
--   $$
--   Thus $A = I + E_{(0,0),(1,0)}$: traffic on path $(1,0)$ slows down path $(0,0)$, but not conversely. Path $(i, 0)$ emits pollutant $i$ at rate $1$, and the paths $(i,1)$ are clean. Then:
--
--   1. $A$ is positive definite: $\langle z, Az\rangle > 0$ for every $z \ne 0$.
--   2. The following flows (listed as $(x_{(0,0)}, x_{(0,1)};\ x_{(1,0)}, x_{(1,1)})$) are Wardrop equilibria:
--   $$
--   x_0 = \bigl(\tfrac14, \tfrac34;\ \tfrac12, \tfrac12\bigr) \in \mathrm{WE}(0,0), \quad
--   x_1 = \bigl(\tfrac5{16}, \tfrac{11}{16};\ \tfrac38, \tfrac58\bigr) \in \mathrm{WE}(0,\tfrac14), \quad
--   x_2 = \bigl(\tfrac18, \tfrac78;\ \tfrac12, \tfrac12\bigr) \in \mathrm{WE}(\tfrac14, 0).
--   $$
--   At each of them both paths of each commodity have the same cost, so the tight sets coincide.
--   3. Reciprocity fails:
--   $$
--   G_0(x_1) - G_0(x_0) = \tfrac1{16} \;\ne\; 0 = G_1(x_2) - G_1(x_0).
--   $$
--
--   A price of $\tfrac14$ on pollutant $1$ moves traffic of commodity $1$ off path $(1,0)$, which relieves path $(0,0)$ and raises pollutant $0$. The same price on pollutant $0$ leaves commodity $1$ unaffected. So the hypothesis that $A$ is symmetric in [section_7_affine_multi_reciprocity](p2m:theorem/bad52c77-b88c-5513-80c9-c73e85b0e2ac) cannot be dropped. For non-separable travel times without a potential, cross-price effects need not be reciprocal.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: "Pricing multiple pollutants" (Section 1, p. 4); Lemma 5.4 and (14) (p. 30); Section 7 (pp. 39-40). Example: the symmetry hypothesis of the affine reciprocity law cannot be dropped.

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Non-symmetric affine travel times: cross-price reciprocity fails** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2: pricing multiple
pollutants, Section 1, p. 4; Lemma 5.4 and (14), p. 30; Section 7, pp. 39–40, on going beyond
separable travel times). Take two commodities `i ∈ {0, 1}`, each with demand `1` and two paths `0, 1`.
The travel times are `τ(x) = A x` with `τ_{(0,0)}(x) = x_{(0,0)} + x_{(1,0)}`, and every other path
`p` has `τ_p(x) = x_p`. So `A = I + E_{(0,0),(1,0)}` is positive definite but not symmetric. Path
`(i, 0)` emits only pollutant `i`, at rate `1`. Then:
1. `⟨z, A z⟩ > 0` for all `z ≠ 0`.
2. `x₀ = (1/4, 3/4; 1/2, 1/2) ∈ WE(0, 0)`, `x₁ = (5/16, 11/16; 3/8, 5/8) ∈ WE(0, 1/4)` and
   `x₂ = (1/8, 7/8; 1/2, 1/2) ∈ WE(1/4, 0)`. At all three equilibria, all paths of each commodity
   have equal cost (the tight sets coincide).
3. `G₀(x₁) − G₀(x₀) = 1/16`, but `G₁(x₂) − G₁(x₀) = 0`. A price step `1/4` on pollutant `1` moves
   pollutant `0`, while the same step on pollutant `0` does not move pollutant `1`. -/
theorem section_7_affine_nonsymmetric_reciprocity_fails :
    let N : Inst := { I := Fin 2, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let A : N.Path → N.Path → ℝ := fun p q =>
      (if p = q then 1 else 0) + (if p.1 = 0 ∧ p.2 = 0 ∧ q.1 = 1 ∧ q.2 = 0 then 1 else 0)
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q
    let g0 : Fin 2 → N.Path → ℝ := fun j ip => if ip.1 = j ∧ ip.2 = 0 then 1 else 0
    let x₀ : N.Flow := fun ip => ![![1 / 4, 3 / 4], ![1 / 2, 1 / 2]] ip.1 ip.2
    let x₁ : N.Flow := fun ip => ![![5 / 16, 11 / 16], ![3 / 8, 5 / 8]] ip.1 ip.2
    let x₂ : N.Flow := fun ip => ![![1 / 8, 7 / 8], ![1 / 2, 1 / 2]] ip.1 ip.2
    let c : (Fin 2 → ℝ) → N.Flow → N.Flow := fun l => Inst.pricedCost τ (Inst.constExt g0) l
    (∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) ∧
    x₀ ∈ N.WE τ (Inst.constExt g0) 0 ∧ x₁ ∈ N.WE τ (Inst.constExt g0) ![0, 1 / 4] ∧
    x₂ ∈ N.WE τ (Inst.constExt g0) ![1 / 4, 0] ∧
    (∀ ip : N.Path, ∀ q : N.P ip.1, c 0 x₀ ip = c 0 x₀ ⟨ip.1, q⟩ ∧
      c ![0, 1 / 4] x₁ ip = c ![0, 1 / 4] x₁ ⟨ip.1, q⟩ ∧
      c ![1 / 4, 0] x₂ ip = c ![1 / 4, 0] x₂ ⟨ip.1, q⟩) ∧
    Inst.totalExt (Inst.constExt g0) 0 x₁ - Inst.totalExt (Inst.constExt g0) 0 x₀ = 1 / 16 ∧
    Inst.totalExt (Inst.constExt g0) 1 x₂ - Inst.totalExt (Inst.constExt g0) 1 x₀ = 0 := by sorry

end CarbonPricingTraffic
