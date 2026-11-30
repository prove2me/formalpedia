-- Prove2me | Theorems.hex_cb.hex_10.Thm_ActuarialValuation_cm1ThieleRHS_expand
-- name    : ActuarialValuation.cm1ThieleRHS_expand
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T22:56:00.51814+00:00
-- url     : https://prove2.me/theorems/cb10eb4d-2185-4de1-9802-61f57088ebbe
-- title:
--   Insurance net outgo and prospective reserves: cm1ThieleRHS_expand
-- statement:
--   Thiele's force-of-interest and mortality death-strain form agrees with the linear ODE form. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   V'=(\delta+\mu)V-(\mu B-P)
--   $$
-- source:
--   Original derived result. Dickson, Hardy and Waters (2020), Policy Values, Chapter 7, printed page 250, Thiele's differential equation. Encyclopedia of Mathematics, Thiele differential equation, https://encyclopediaofmath.org/wiki/Thiele_differential_equation; Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2020), Policy values and Thiele, https://www.kriso.ee/actuarial-mathematics-life-contingent-risks-3rd-db-9781108478083.html; Oxford Mathematics actuarial reserves and Thiele lecture, https://www.stats.ox.ac.uk/~winkel/bs4b11.pdf. Parent topic: Continuous force of interest and mortality, constant-force prospective reserves, Thiele's differential equation and terminal condition. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Additional IFoA source syllabus: https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_54.hex_32.Def_actuarial_cm1ForceNetOutgo
import Definitions.hex_9a.hex_31.Def_actuarial_cm1ThieleRHS

namespace ActuarialValuation

theorem cm1ThieleRHS_expand (δ μ B P V : ℝ) : cm1ThieleRHS δ μ B P V = (δ+μ)*V - cm1ForceNetOutgo μ B P := by sorry

end ActuarialValuation
