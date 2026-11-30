-- Prove2me | Theorems.hex_9f.hex_0b.Thm_ActuarialValuation_cm1ThieleReserve_issue_value
-- name    : ActuarialValuation.cm1ThieleReserve_issue_value
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T22:58:23.853992+00:00
-- url     : https://prove2.me/theorems/9f0b0c2a-90a5-4ff8-9142-0932c0f21f74
-- title:
--   Valuation of continuous benefits: cm1ThieleReserve_issue_value
-- statement:
--   The continuous prospective reserve at issue equals expected claims less expected premiums. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   V(0)=PV_B-PV_P
--   $$
-- source:
--   Original derived result. Dickson, Hardy and Waters (2020), Policy Values, Chapter 7, printed page 250, Thiele's differential equation. Encyclopedia of Mathematics, Thiele differential equation, https://encyclopediaofmath.org/wiki/Thiele_differential_equation; Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2020), Policy values and Thiele, https://www.kriso.ee/actuarial-mathematics-life-contingent-risks-3rd-db-9781108478083.html; Oxford Mathematics actuarial reserves and Thiele lecture, https://www.stats.ox.ac.uk/~winkel/bs4b11.pdf. Parent topic: Continuous force of interest and mortality, constant-force prospective reserves, Thiele's differential equation and terminal condition. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Additional IFoA source syllabus: https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_f2.hex_e0.Def_actuarial_cm1ThieleReserve
import Definitions.hex_94.hex_1e.Def_actuarial_cm1ForceBenefitPV
import Definitions.hex_fe.hex_29.Def_actuarial_cm1ForcePremiumPV

namespace ActuarialValuation

theorem cm1ThieleReserve_issue_value (δ μ B P T : ℝ) : cm1ThieleReserve δ μ B P T 0 = cm1ForceBenefitPV δ μ B T - cm1ForcePremiumPV δ μ P T := by sorry

end ActuarialValuation
