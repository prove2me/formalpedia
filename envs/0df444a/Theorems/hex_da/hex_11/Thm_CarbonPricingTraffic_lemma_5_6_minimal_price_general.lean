-- Prove2me | Theorems.hex_da.hex_11.Thm_CarbonPricingTraffic_lemma_5_6_minimal_price_general
-- name    : CarbonPricingTraffic.lemma_5_6_minimal_price_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:37:38.256949+00:00
-- url     : https://prove2.me/theorems/da119030-56f4-5ac7-9904-d0de5d58f8cd
-- title:
--   A minimal implementing price exists for continuous costs
-- statement:
--   Consider a single externality class with travel times $\tau$ and externality $g$ that are continuous on the feasible set $F$. Suppose the budget $B$ is implementable, i.e. there are a price $t\ge0$ and an equilibrium $x\in\mathrm{WE}(t)$ with $G(x)\le B$. Then there is a **least** such price:
--   $$
--   \underline\lambda=\min\{t\ge0:\ \exists\,x\in\mathrm{WE}(t)\ \text{with}\ G(x)\le B\}
--   $$
--   exists.
--
--   In Lemma 5.6 this minimum is the lower end of the interval of market-equilibrium prices. Its existence is argued there for constant externalities and travel times with a convex potential. It holds for arbitrary continuous travel times and externalities, because the set of implementing prices is closed and bounded below by $0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 5.6 and the remark after Claim 5.1 (p. 34), generalized to continuous costs

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **A minimal implementing price exists** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 5.6 and the remark after Claim 5.1, p. 34:
"`λ = min L([0, B])` is well-defined", here for arbitrary continuous travel times and externalities
of a single class). Let `τ` and `g` be continuous on `F`. If the budget `B` is implementable, i.e.
some price `t ≥ 0` has an equilibrium `x ∈ WE(t)` with `G(x) ≤ B`, then there is a least such
price. -/
theorem lemma_5_6_minimal_price_general (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g : N.Flow → N.Flow) (hg : ContinuousOn g N.feasible)
    (B : ℝ) (hB : ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
      Inst.totalExt (fun (_ : Unit) => g) () x ≤ B) :
    ∃ t₀ : ℝ, (0 ≤ t₀ ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t₀),
        Inst.totalExt (fun (_ : Unit) => g) () x ≤ B) ∧
      ∀ t : ℝ, 0 ≤ t → (∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
        Inst.totalExt (fun (_ : Unit) => g) () x ≤ B) → t₀ ≤ t := by sorry

end CarbonPricingTraffic
