-- Prove2me | Theorems.hex_5c.hex_63.Thm_ActuarialValuation_cm1ThieleReserve_ODE
-- name    : ActuarialValuation.cm1ThieleReserve_ODE
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T22:59:15.705904+00:00
-- url     : https://prove2.me/theorems/5c638f18-d23a-4a70-8a51-797b32706a83
-- title:
--   Valuation of continuous benefits: cm1ThieleReserve_ODE
-- statement:
--   The prospective reserve solves the classical Thiele differential equation under the nonzero combined force. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   V'(t)=P+\delta V(t)-\mu(B-V(t))
--   $$
-- source:
--   Original derived result. Dickson, Hardy and Waters (2020), Policy Values, Chapter 7, printed page 250, Thiele's differential equation. Encyclopedia of Mathematics, Thiele differential equation, https://encyclopediaofmath.org/wiki/Thiele_differential_equation; Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2020), Policy values and Thiele, https://www.kriso.ee/actuarial-mathematics-life-contingent-risks-3rd-db-9781108478083.html; Oxford Mathematics actuarial reserves and Thiele lecture, https://www.stats.ox.ac.uk/~winkel/bs4b11.pdf. Parent topic: Continuous force of interest and mortality, constant-force prospective reserves, Thiele's differential equation and terminal condition. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Additional IFoA source syllabus: https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_f2.hex_e0.Def_actuarial_cm1ThieleReserve
import Definitions.hex_9a.hex_31.Def_actuarial_cm1ThieleRHS

namespace ActuarialValuation

theorem cm1ThieleReserve_ODE (δ μ B P T t : ℝ) (hk : δ+μ ≠ 0) : deriv (cm1ThieleReserve δ μ B P T) t = cm1ThieleRHS δ μ B P (cm1ThieleReserve δ μ B P T t) := by sorry

end ActuarialValuation
