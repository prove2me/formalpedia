-- Prove2me | Theorems.hex_72.hex_86.Thm_ActuarialValuation_clVolumeFactor_nonneg
-- name    : ActuarialValuation.clVolumeFactor_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T07:28:20.836008+00:00
-- url     : https://prove2.me/theorems/7286a202-d58e-4e5c-8ee1-3e69402517b8
-- title:
--   Cumulative triangles and selected development factors: clVolumeFactor_nonneg
-- statement:
--   Nonnegative claims and positive exposure make the factor nonnegative. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   N_j\ge0,D_j>0\Rightarrow f_j\ge0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 283. Klaus D. Schmidt, Methods and Models of Loss Reserving Based on Run-Off Triangles, Casualty Actuarial Society Forum (2006), https://www.casact.org/sites/default/files/database/forum_06fforum_273.pdf; Casualty Actuarial Society, The Bornhuetter-Ferguson Principle (2008), https://www.casact.org/sites/default/files/2021-07/Bornhuetter-Ferguson-Schmidt-Zocher.pdf. Parent topic: Finite cumulative claim triangles, volume-weighted age-to-age factors, development-to-ultimate and Bornhuetter-Ferguson reserve valuation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.casact.org/sites/default/files/database/forum_06fforum_273.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_04.hex_0d.Def_actuarial_clLinkNumerator
import Definitions.hex_f9.hex_76.Def_actuarial_clLinkDenominator
import Definitions.hex_5c.hex_b1.Def_actuarial_clVolumeFactor

namespace ActuarialValuation

theorem clVolumeFactor_nonneg (p : ℕ → ℕ → ℝ) (m j : ℕ) (hN : 0 ≤ clLinkNumerator p m j) (hD : 0 < clLinkDenominator p m j) : 0 ≤ clVolumeFactor p m j := by sorry

end ActuarialValuation
