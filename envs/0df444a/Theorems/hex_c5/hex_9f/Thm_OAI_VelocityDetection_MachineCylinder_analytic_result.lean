-- Prove2me | Theorems.hex_c5.hex_9f.Thm_OAI_VelocityDetection_MachineCylinder_analytic_result
-- name    : OAI.VelocityDetection.MachineCylinder.analytic_result
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T09:45:31.804301+00:00
-- url     : https://prove2.me/theorems/c59f7909-73c9-5a30-a2dd-48b501d2620a
-- title:
--   Integral velocity-field detection of halting on the plane times the circle (Theorem 1.1, item 2)
-- statement:
--   For every viscosity $\nu>0$, every deterministic Turing machine $M$ (Mathlib's `TM0.Machine` with $b$ symbols and $N$ states, $b,N\neq 0$) and every input word $w$, the explicit force `OAI.VelocityDetection.MachineCylinder.force` $\nu\, M\, w$ of this split has the following properties.
--
--   1. It is smooth on space-time and all its mixed derivatives are bounded globally in space and time.
--   2. It does not depend on the third coordinate, and on every finite time interval $[0,T]$ its horizontal support lies in one compact set.
--   3. There is a smooth velocity field $u$ on $\mathbb R^2\times\mathbb T$, in the cylinder solution class, that solves the forced incompressible Navier-Stokes system with zero pressure; for all $t\ge 0$ its third component is nonnegative and integrable; the integral of that component over the observation half-plane times the circle passes the detection event exactly when $M$ halts on $w$; and every competitor $(v,q)$ in the cylinder class solving the system with the same force has $v=u$ and $q=0$ for all $t\ge 0$.
--
--   This is the plane-times-circle half of Theorem 1.1 of the paper, for the force written out in the definitions. Computability of the viscosity plays no role in this half and is not assumed. In Lean (namespace `OAI.VelocityDetection.MachineCylinder`):
--
--   ```lean
--   theorem analytic_result (ν : ℝ) (hν : 0 < ν)
--       (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
--       ContDiff ℝ ∞ (uncurry (force ν M w)) ∧
--       UniformDerivatives.Bounded (fun _ : Unit => uncurry (force ν M w)) ∧
--       (∀ t X z, force ν M w t (update X 2 z) = force ν M w t X) ∧
--       (∀ T : ℝ, ∃ K : Set (Coord 2), IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) T,
--         ∀ X : Coord 3, horizontal X ∉ K → force ν M w t X = 0) ∧
--       ∃ u : VectorField 3,
--         ContDiff ℝ ∞ (uncurry u) ∧
--         Cylinder.ComparisonClass (fun t x => u t (Cylinder.join x)) (fun _ _ => 0) ∧
--         NavierStokes ν u (fun _ _ => 0) (force ν M w) ∧
--         (∀ t ≥ 0, (∀ x, 0 ≤ u t (Cylinder.join x) 2) ∧
--           Integrable (fun x => u t (Cylinder.join x) 2) Cylinder.measure) ∧
--         (Observation.planeEvent u ↔ (TM0.eval M w).Dom) ∧
--         (∀ (v : VectorField 3) (q : ScalarField 3),
--           Cylinder.ComparisonClass (fun t x => v t (Cylinder.join x))
--             (fun t x => q t (Cylinder.join x)) →
--           NavierStokes ν v q (force ν M w) →
--           ∀ t ≥ 0, (∀ x, v t x = u t x) ∧ (∀ x, q t x = 0))
--   ```
--
--   **Definitions.** The solution class, the Navier-Stokes system and the observation event are those of the published bundle `Def_NavierStokesVelocity`; the force is defined in the definitions bundle `OAIQ539Nsv002` of this split.
--
--   **Used by.** The proof of `OAI.VelocityDetection.main_result` imports it.
--
--   The mathematics and the Lean code are OpenAI's: *Velocity-Field Detection of Computation in Forced Navier-Stokes Flows*, OpenAI Math Release, September 27, 2026, in the repository [github.com/openai/math](https://github.com/openai/math) (result family 376; paper [manuscript.pdf](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Velocity-Field-Detection-of-Computation-in-Forced-Navier-Stokes-Flows-September-27-2026/manuscript.pdf); Lean in lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection at commit 3344da5, Apache License 2.0), ported to Lean 4.33.1 and Mathlib 0df444a.
-- source:
--   OpenAI, Velocity-Field Detection of Computation in Forced Navier-Stokes Flows, OpenAI Math Release, September 27, 2026, https://github.com/openai/math (result family 376; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Velocity-Field-Detection-of-Computation-in-Forced-Navier-Stokes-Flows-September-27-2026/manuscript.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/MachineCylinder.lean (declaration OAI.VelocityDetection.MachineCylinder.analytic_result)

import Mathlib
import Definitions.hex_94.hex_e7.Def_NavierStokesVelocity
import Definitions.hex_c7.hex_42.Def_OAIQ539Nsv002

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MachineCylinder
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Set Function
open Set Function MeasureTheory
open Turing Stacks
variable {b N : ℕ} [NeZero b] [NeZero N]

theorem analytic_result (ν : ℝ) (hν : 0 < ν)
    (M : TM0.Machine (Fin b) (Fin N)) (w : List (Fin b)) :
    ContDiff ℝ ∞ (uncurry (force ν M w)) ∧
    UniformDerivatives.Bounded (fun _ : Unit => uncurry (force ν M w)) ∧
    (∀ t X z, force ν M w t (update X 2 z) = force ν M w t X) ∧
    (∀ T : ℝ, ∃ K : Set (Coord 2), IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) T,
      ∀ X : Coord 3, horizontal X ∉ K → force ν M w t X = 0) ∧
    ∃ u : VectorField 3,
      ContDiff ℝ ∞ (uncurry u) ∧
      Cylinder.ComparisonClass (fun t x => u t (Cylinder.join x)) (fun _ _ => 0) ∧
      NavierStokes ν u (fun _ _ => 0) (force ν M w) ∧
      (∀ t ≥ 0, (∀ x, 0 ≤ u t (Cylinder.join x) 2) ∧
        Integrable (fun x => u t (Cylinder.join x) 2) Cylinder.measure) ∧
      (Observation.planeEvent u ↔ (TM0.eval M w).Dom) ∧
      (∀ (v : VectorField 3) (q : ScalarField 3),
        Cylinder.ComparisonClass (fun t x => v t (Cylinder.join x))
          (fun t x => q t (Cylinder.join x)) →
        NavierStokes ν v q (force ν M w) →
        ∀ t ≥ 0, (∀ x, v t x = u t x) ∧ (∀ x, q t x = 0)) := by
  sorry

end VelocityDetection.MachineCylinder
end

end OAI
end
