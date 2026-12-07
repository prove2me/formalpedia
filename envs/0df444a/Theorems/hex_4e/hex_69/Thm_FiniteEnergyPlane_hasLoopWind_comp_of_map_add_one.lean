-- Prove2me | Theorems.hex_4e.hex_69.Thm_FiniteEnergyPlane_hasLoopWind_comp_of_map_add_one
-- name    : FiniteEnergyPlane.hasLoopWind_comp_of_map_add_one
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T17:55:29.49962+00:00
-- url     : https://prove2.me/theorems/4e69ce7b-4a7f-5c79-8925-c7c6ca8e516d
-- title:
--   Winding number is invariant under degree-one reparametrization
-- statement:
--   Let $f:\mathbb{R}\to\mathbb{C}\setminus\{0\}$ be a continuous $1$-periodic loop with winding number $k$ around $0$, and let $\psi:\mathbb{R}\to\mathbb{R}$ be continuous with $\psi(t+1)=\psi(t)+1$ for all $t$. Then $f\circ\psi$ is a continuous $1$-periodic loop in $\mathbb{C}\setminus\{0\}$ with winding number $k$.
--
--   Role: winding numbers are invariant under degree-one reparametrizations of the circle, for instance those induced by automorphisms of the unit disk.
--
--   **Formalization Note** The winding number is `HasLoopWind f k` of `FiniteEnergyPlane_Winding` (continuity, period $1$, no zeros, and a continuous argument with total change $2\pi k$ over $[0,1]$).
-- source:
--   Elementary topology

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- The winding number of a loop in `ℂ \ {0}` is unchanged by a degree-one reparametrization:
if `ψ : ℝ → ℝ` is continuous with `ψ (t + 1) = ψ t + 1` for all `t`, then `f ∘ ψ` has the same
winding number as `f`. -/
theorem hasLoopWind_comp_of_map_add_one {f : ℝ → ℂ} {k : ℤ} (hf : HasLoopWind f k) (ψ : ℝ → ℝ)
    (hψ : Continuous ψ) (hψ1 : ∀ t, ψ (t + 1) = ψ t + 1) :
    HasLoopWind (fun t => f (ψ t)) k := by
  sorry

end FiniteEnergyPlane
