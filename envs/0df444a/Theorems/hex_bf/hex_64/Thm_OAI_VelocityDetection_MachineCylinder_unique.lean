-- Prove2me | Theorems.hex_bf.hex_64.Thm_OAI_VelocityDetection_MachineCylinder_unique
-- name    : OAI.VelocityDetection.MachineCylinder.unique
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T09:44:25.995163+00:00
-- url     : https://prove2.me/theorems/bf645066-d692-58fb-b78e-1f3340b510aa
-- title:
--   OAI.VelocityDetection.MachineCylinder.unique: intermediate lemma from OpenAI, Velocity-Field Detection of Computation in Forced Navier-Stokes Flows
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.VelocityDetection.main_result`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Velocity-Field Detection of Computation in Forced Navier-Stokes Flows*, OpenAI Math Release, September 27, 2026, result family 376, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.VelocityDetection.MachineCylinder.unique` of [lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/MachineCylinder.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/MachineCylinder.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.VelocityDetection.MachineCylinder`, with `open scoped BigOperators Topology ContDiff`, `open Set Function Filter`, `open Set Function Filter MeasureTheory`, `open scoped Topology BigOperators ContDiff`, `open scoped Topology ContDiff BigOperators`, `open scoped Topology ContDiff ZeroAtInfty`, `open scoped Topology ContDiff ZeroAtInfty BigOperators`, `open scoped Topology`, `open scoped Topology ContDiff BigOperators ZeroAtInfty`, `open Set Function`, `open Set Function MeasureTheory`, `open Turing Stacks`):
--
--   ```lean
--   theorem unique (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
--       (w : List (Fin b)) {v : VectorField 3} {q : ScalarField 3}
--       (hv : Cylinder.ComparisonClass (fun t x => v t (Cylinder.join x))
--         (fun t x => q t (Cylinder.join x)))
--       (hNS : NavierStokes ν v q (force ν M w)) :
--       ∀ t ≥ 0, (∀ x, v t x = velocity ν hν M w t x) ∧ (∀ x, q t x = 0)
--   ```
--
--   **Definitions.** The statement is written with `OAI.VelocityDetection.MachineCylinder.force` and `OAI.VelocityDetection.MachineCylinder.velocity` (definitions bundle `OAIQ539Nsv002` of this split); `OAI.VelocityDetection.Coord`, `OAI.VelocityDetection.NavierStokes`, `OAI.VelocityDetection.ScalarField`, `OAI.VelocityDetection.VectorField`, `OAI.VelocityDetection.Cylinder.ComparisonClass`, `OAI.VelocityDetection.Cylinder.Space` and `OAI.VelocityDetection.Cylinder.join` (the published bundle `Def_NavierStokesVelocity`).
--
--   **Used by.** The proof of `OAI.VelocityDetection.MachineCylinder.analytic_result` of this split imports it.
-- source:
--   OpenAI, Velocity-Field Detection of Computation in Forced Navier-Stokes Flows, OpenAI Math Release, September 27, 2026, https://github.com/openai/math (result family 376; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Velocity-Field-Detection-of-Computation-in-Forced-Navier-Stokes-Flows-September-27-2026/manuscript.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/NavierStokes/VelocityDetection/MachineCylinder.lean (declaration OAI.VelocityDetection.MachineCylinder.unique)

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

theorem unique (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) {v : VectorField 3} {q : ScalarField 3}
    (hv : Cylinder.ComparisonClass (fun t x => v t (Cylinder.join x))
      (fun t x => q t (Cylinder.join x)))
    (hNS : NavierStokes ν v q (force ν M w)) :
    ∀ t ≥ 0, (∀ x, v t x = velocity ν hν M w t x) ∧ (∀ x, q t x = 0) := by
  sorry

end VelocityDetection.MachineCylinder
end

end OAI
end
