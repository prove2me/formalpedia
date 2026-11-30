-- Prove2me | Theorems.hex_bf.hex_ab.Thm_ActuarialValuation_commGrossReconciliation_zero
-- name    : ActuarialValuation.commGrossReconciliation_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T06:14:57.054386+00:00
-- url     : https://prove2.me/theorems/bfab731f-f3db-4302-98c3-3ebb7bc12c26
-- title:
--   Finite commutation functions: commGrossReconciliation_zero
-- statement:
--   At zero maturity only immediate survival endowment value remains. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   G_0=D_x
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 50. Institute of Actuaries, International Actuarial Notation, Commutation Functions, https://www.actuaries.org.uk/system/files/documents/pdf/0042-0071.pdf; Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2009), Chapter 5, Annuities, https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/annuities/6E4AF10872F5D04E3437447F025ECA97. Parent topic: Discounted survivor and death functions, term annuities, term assurances, endowment and finite-life present value decomposition. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuaries.org.uk/system/files/documents/pdf/0042-0071.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_0c.hex_bb.Def_actuarial_commDiscountedLives
import Definitions.hex_9d.hex_22.Def_actuarial_commGrossReconciliation

namespace ActuarialValuation

theorem commGrossReconciliation_zero (l : ℕ → ℝ) (v : ℝ) (x : ℕ) : commGrossReconciliation l v x 0 = commDiscountedLives l v x := by sorry

end ActuarialValuation
