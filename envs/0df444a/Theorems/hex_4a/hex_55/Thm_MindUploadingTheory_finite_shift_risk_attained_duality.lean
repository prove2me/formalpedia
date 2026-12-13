-- Prove2me | Theorems.hex_4a.hex_55.Thm_MindUploadingTheory_finite_shift_risk_attained_duality
-- name    : MindUploadingTheory.finite_shift_risk_attained_duality
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:24:08.540805+00:00
-- url     : https://prove2.me/theorems/4a5575b2-f59e-58d1-9371-3b2cc3c5b348
-- title:
--   Attained primal and dual witnesses for worst environment risk
-- statement:
--   For every finite nonempty metric outcome space, nominal probability law, real loss and nonnegative radius, a worst transport plan and a least dual certificate both exist and have equal risk. This includes radius zero and nominal laws with zero-mass outcomes.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicitly specified model for the remaining questions, 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU A24 main robust-risk question, finite-support specialization with attainment; no arbitrary-support or discontinuous infinite-space attainment assertion.

import Definitions.hex_c8.hex_45.Def_MUT_JointEnvironmentShift
open scoped BigOperators

namespace MindUploadingTheory

theorem finite_shift_risk_attained_duality
    {X : Type} [Fintype X] [Nonempty X] [MetricSpace X]
    (p loss : X → ℝ) (hp : IsFiniteLaw p)
    (rho : ℝ) (hrho : 0 ≤ rho) :
    ∃ (g : X → X → ℝ) (lambda : ℝ) (phi : X → ℝ),
      FiniteShiftPlan p rho g ∧ ShiftDualFeasible loss lambda phi ∧
      shiftPlanRisk g loss = shiftDualRisk p rho lambda phi ∧
      (∀ h, FiniteShiftPlan p rho h → shiftPlanRisk h loss ≤ shiftPlanRisk g loss) ∧
      (∀ a psi, ShiftDualFeasible loss a psi →
        shiftDualRisk p rho lambda phi ≤ shiftDualRisk p rho a psi) := by sorry

end MindUploadingTheory
