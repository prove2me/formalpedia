-- Prove2me | Theorems.hex_cb.hex_8e.Thm_CarbonPricingTraffic_lemma_4_1_multi_cross_price
-- name    : CarbonPricingTraffic.lemma_4_1_multi_cross_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:49:14.532659+00:00
-- url     : https://prove2.me/theorems/cb8eef80-0bf8-5150-9336-1ca82cf31e2a
-- title:
--   Cross-price effects on externalities can be positive
-- statement:
--   Consider a single commodity with demand $1$ routed over three parallel edges $e_1,e_2,e_3$ with constant travel times
--   $$\tau_{e_1}=0,\qquad \tau_{e_2}=1,\qquad \tau_{e_3}=3,$$
--   and two externality classes $j\in\{1,2\}$ with constant per-unit factors $g_{e_1}=(1,0)$, $g_{e_2}=(0,1)$ and $g_{e_3}=(0,0)$. The class-$j$ externality of a flow $x$ is $G_j(x)=\sum_e g_{e,j}\,x_e$. Then:
--
--   1. at prices $\lambda=(0,0)$ every Wardrop equilibrium satisfies $G_2(x)=0$;
--   2. at prices $\lambda=(2,0)$ every Wardrop equilibrium satisfies $G_2(x)=1$;
--   3. both equilibrium sets are nonempty.
--
--   Raising only the price of class $1$ therefore strictly increases the externality of class $2$. Lemma 4.1 and Remark 4.1 show that each class's own externality is non-increasing in its own price, and the multi-class version shows that $\sum_j(\lambda^2_j-\lambda^1_j)(G_j(x^2)-G_j(x^1))\le0$. This example shows that nothing stronger holds componentwise: cross-price effects on the other classes can be positive, so a monotone search over a single price cannot be run class by class.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 and Remark 4.1, p. 25 (sharpness of the multi-class monotonicity)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Cross-price effects can be positive** (sharpness of the multi-class version of Lemma 4.1 and
Remark 4.1, p. 25, of Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2). Three parallel edges with constant travel times `0, 1, 3`, demand
`1`, and two externality classes with factors `g_{e₁} = (1, 0)`, `g_{e₂} = (0, 1)`, `g_{e₃} = (0, 0)`.
At prices `λ = (0, 0)` the unique Wardrop equilibrium uses `e₁`, so `G₂ = 0`; at `λ = (2, 0)` the
unique Wardrop equilibrium uses `e₂`, so `G₂ = 1`. Raising the price of class 1 alone thus
increases the externality of class 2. -/
theorem lemma_4_1_multi_cross_price :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 3) = 0 then 0 else
      if (ip.2 : Fin 3) = 1 then 1 else 3
    let g : Fin 2 → N.Flow → N.Flow :=
      Inst.constExt (fun j (ip : N.Path) => if (ip.2 : Fin 3).val = j.val then 1 else 0)
    (∀ x ∈ N.WE τ g (fun _ => 0), Inst.totalExt g 1 x = 0) ∧
      (∀ x ∈ N.WE τ g (fun j => if j = 0 then 2 else 0), Inst.totalExt g 1 x = 1) ∧
      (N.WE τ g (fun _ => 0)).Nonempty ∧ (N.WE τ g (fun j => if j = 0 then 2 else 0)).Nonempty := by sorry

end CarbonPricingTraffic
