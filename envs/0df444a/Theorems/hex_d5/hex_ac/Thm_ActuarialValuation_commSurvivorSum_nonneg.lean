-- Prove2me | Theorems.hex_d5.hex_ac.Thm_ActuarialValuation_commSurvivorSum_nonneg
-- name    : ActuarialValuation.commSurvivorSum_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T06:09:06.478397+00:00
-- url     : https://prove2.me/theorems/d5ac9b7a-bfe0-4d1e-bc19-6ce975204120
-- title:
--   Finite commutation functions: commSurvivorSum_nonneg
-- statement:
--   Nonnegative individual discounted lives give nonnegative annuity numerator. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   N_{x:n}\ge0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 50. Institute of Actuaries, International Actuarial Notation, Commutation Functions, https://www.actuaries.org.uk/system/files/documents/pdf/0042-0071.pdf; Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2009), Chapter 5, Annuities, https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/annuities/6E4AF10872F5D04E3437447F025ECA97. Parent topic: Discounted survivor and death functions, term annuities, term assurances, endowment and finite-life present value decomposition. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuaries.org.uk/system/files/documents/pdf/0042-0071.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_0c.hex_bb.Def_actuarial_commDiscountedLives
import Definitions.hex_79.hex_b3.Def_actuarial_commSurvivorSum

namespace ActuarialValuation

theorem commSurvivorSum_nonneg (l : ℕ → ℝ) (v : ℝ) (x n : ℕ) (h : ∀ k ∈ Finset.range n, 0 ≤ commDiscountedLives l v (x+k)) : 0 ≤ commSurvivorSum l v x n := by sorry

end ActuarialValuation
