-- Prove2me | Theorems.hex_52.hex_75.Thm_ActuarialAnnuities_level_geometric_one
-- name    : ActuarialAnnuities.level_geometric_one
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-12T20:02:56.305989+00:00
-- url     : https://prove2.me/theorems/5275cf1b-e46e-4362-8b24-5c5f2c653355
-- title:
--   Level Geometric One
-- statement:
--   A geometric ratio of one gives level benefits.
--
--   Mathematical relation:
--
--   $$
--   r=1\Longrightarrow b_j=c
--   $$
--
--   Timing and admissibility conditions are the exact conditions of the declaration. Cash amounts are per instalment and present values are at valuation time zero.
-- source:
--   Original derived finite-cashflow result, contextual source page 161, Increasing annuities (Chapter 5, section 5.10). D. C. M. Dickson, M. R. Hardy and H. R. Waters (2020), Actuarial Mathematics for Life Contingent Risks, third edition, Cambridge University Press. https://www.cambridge.org/highereducation/books/actuarial-mathematics-for-life-contingent-risks/281DA4E8D523A6B23280ADC3D165AFDA/contents/4EB4E907782E2CD9CF0447D8F5DF1F6E. The cited page identifies the surrounding topic, not a numbered theorem with this exact Lean signature.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_7d.hex_db.Def_actuarial_bLevel
import Definitions.hex_09.hex_b3.Def_actuarial_bGeometric

namespace ActuarialAnnuities

theorem level_geometric_one (a j : ℕ) (c : ℝ) : bGeometric a c 1 j = bLevel c j := by sorry

end ActuarialAnnuities
