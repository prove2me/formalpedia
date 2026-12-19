-- Prove2me | Theorems.hex_bc.hex_6c.Thm_CarbonPricingTraffic_section_7_ev_win_combustion_lose
-- name    : CarbonPricingTraffic.section_7_ev_win_combustion_lose
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:32:16.071696+00:00
-- url     : https://prove2.me/theorems/bc6cbd3f-0600-5dce-9dcf-791d73d4c1bc
-- title:
--   Winners and losers of a carbon price: electric vehicles gain, combustion cars lose
-- statement:
--   Section 1 of the paper points out that commodities with the same origin and destination can model "different vehicle classes with different emission profiles (e.g., cars with combustion engines, EVs, and trucks)", and Section 7 names the distributional effects of pricing as a next step. This theorem gives the simplest instance in which a carbon price creates **winners and losers** among the vehicle classes.
--
--   **Instance.** Two parallel roads $A$ and $B$ have travel times $\ell_A$ and $\ell_B+\tfrac12$, where $\ell_A,\ell_B$ are the road loads. Two vehicle classes, each with demand $1$, share them:
--
--   - *combustion cars* emit $1$ unit on road $A$ and $0$ on road $B$;
--   - *electric vehicles* emit nothing.
--
--   At carbon price $\lambda$, a car on road $A$ pays $\ell_A+\lambda$, and every other path costs its travel time.
--
--   **Theorem.**
--
--   1. *No price.* At $\lambda=0$, every Wardrop equilibrium has loads $\ell_A=\tfrac54$ and $\ell_B=\tfrac34$, and every used path costs $\tfrac54$, for both classes.
--   2. *Price $\lambda\ge\tfrac12$.* Every Wardrop equilibrium sends all cars on road $B$ and all electric vehicles on road $A$. Cars then pay $\tfrac32$ (more than $\tfrac54$), electric vehicles pay $1$ (less than $\tfrac54$), and the emission is $0$. Such an equilibrium exists for every $\lambda\ge\tfrac12$.
--
--   The carbon price sorts the classes: polluting cars move to the road where they emit nothing, which decongests the other road for the clean vehicles. Electric-vehicle drivers are better off, and combustion-car drivers are worse off even though they end up paying no carbon charge at all.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4 ("Carbon pricing": vehicle classes with different emission profiles, e.g. combustion cars, EVs, trucks) and Section 7, p. 40 (distributional effects of pricing)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Winners and losers of a carbon price: electric vehicles gain, combustion cars lose**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 1, p. 4: commodities with the same origin and destination may model "different vehicle
classes with different emission profiles (e.g., cars with combustion engines, EVs, and trucks)";
Section 7, p. 40: "distributional effects of pricing"). Two parallel roads `A` (travel time `ℓ_A`)
and `B` (travel time `ℓ_B + 1/2`) are shared by commodity `0` (combustion cars, demand `1`,
emitting `1` on `A` and `0` on `B`) and commodity `1` (electric vehicles, demand `1`, no
emissions). Path `p` of either commodity is road `p` (`0 = A`, `1 = B`).
1. At price `0`, every Wardrop equilibrium has loads `ℓ_A = 5/4`, `ℓ_B = 3/4`, and every used path
   costs `5/4`, for both vehicle classes.
2. For every price `λ ≥ 1/2`, every Wardrop equilibrium sends all cars on `B` and all electric
   vehicles on `A`; cars then pay `3/2`, electric vehicles `1`, and the emission is `0`. Such an
   equilibrium exists. -/
theorem section_7_ev_win_combustion_lose :
    let N : Inst := { I := Fin 2, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.2 : Fin 2) = 0 then x ⟨0, 0⟩ + x ⟨1, 0⟩ else x ⟨0, 1⟩ + x ⟨1, 1⟩ + 1 / 2
    let g : N.Path → ℝ := fun ip => if (ip.1 : Fin 2) = 0 ∧ (ip.2 : Fin 2) = 0 then 1 else 0
    (∀ x ∈ N.WE1 τ g 0, x ⟨0, 0⟩ + x ⟨1, 0⟩ = 5 / 4 ∧ x ⟨0, 1⟩ + x ⟨1, 1⟩ = 3 / 4 ∧
      ∀ ip : N.Path, 0 < x ip → τ x ip + 0 * g ip = 5 / 4) ∧
    ∀ l : ℝ, 1 / 2 ≤ l →
      (∀ x ∈ N.WE1 τ g l, x ⟨0, 1⟩ = 1 ∧ x ⟨1, 0⟩ = 1 ∧
        τ x ⟨0, 1⟩ + l * g ⟨0, 1⟩ = 3 / 2 ∧ τ x ⟨1, 0⟩ + l * g ⟨1, 0⟩ = 1 ∧ N.G1 g x = 0) ∧
      (N.WE1 τ g l).Nonempty := by sorry

end CarbonPricingTraffic
