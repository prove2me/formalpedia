-- Prove2me | Theorems.hex_83.hex_68.Thm_ActuarialAnnuities_udd_monotone
-- name    : ActuarialAnnuities.udd_monotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-12T20:06:07.003453+00:00
-- url     : https://prove2.me/theorems/8368c49f-9b93-4be0-a78c-163affe1725f
-- title:
--   Udd Monotone
-- statement:
--   UDD gives nonincreasing interpolated survival within a year.
--
--   Mathematical relation:
--
--   $$
--   f\le g,\ S(u+1)\le S(u)\Longrightarrow S(u+g)\le S(u+f)
--   $$
--
--   Timing and admissibility conditions are the exact conditions of the declaration. Cash amounts are per instalment and present values are at valuation time zero.
-- source:
--   Original derived finite-cashflow result, contextual source page 165, UDD approximation (Chapter 5, section 5.11.2). D. C. M. Dickson, M. R. Hardy and H. R. Waters (2020), Actuarial Mathematics for Life Contingent Risks, third edition, Cambridge University Press. https://www.cambridge.org/highereducation/books/actuarial-mathematics-for-life-contingent-risks/281DA4E8D523A6B23280ADC3D165AFDA/contents/4EB4E907782E2CD9CF0447D8F5DF1F6E. The cited page identifies the surrounding topic, not a numbered theorem with this exact Lean signature.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_68.hex_77.Def_actuarial_bUDD

namespace ActuarialAnnuities

theorem udd_monotone (s0 s1 f g : ℝ) (hs : s1 ≤ s0) (hfg : f ≤ g) : bUDD s0 s1 g ≤ bUDD s0 s1 f := by sorry

end ActuarialAnnuities
