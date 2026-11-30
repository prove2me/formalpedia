-- Prove2me | Theorems.hex_d6.hex_b4.Thm_ActuarialValuation_msTwoStep_row_mass
-- name    : ActuarialValuation.msTwoStep_row_mass
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T13:56:05.799986+00:00
-- url     : https://prove2.me/theorems/d6b479cf-7aff-4d24-9c6d-a349703b57c8
-- title:
--   Finite-state transition and probability conservation: msTwoStep_row_mass
-- statement:
--   A second row-stochastic period preserves the conditional first-period row mass. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   Σ_k(TU)_{ik}=Σ_jT_ij
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 305. S. David Promislow, Fundamentals of Actuarial Mathematics, third edition (2015), Chapter 19, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Dickson Hardy Waters (2009), Actuarial Mathematics for Life Contingent Risks, Chapter 8, https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/multiple-state-models/BFEB2CD04A3EA012FCB1C7E3A326E9A0; Buchardt, Møller and Schmidt, Cash flows and policyholder behaviour in the semi-Markov life insurance setup (2015), https://www.tandfonline.com/doi/full/10.1080/03461238.2013.879919. Parent topic: Finite discrete-time nonstationary and duration-dependent multi-state actuarial benefits, transition probabilities, reserve recursion, disability and surrender cashflows. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/multiple-state-models/BFEB2CD04A3EA012FCB1C7E3A326E9A0

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_4f.hex_ae.Def_actuarial_msRowMass
import Definitions.hex_05.hex_92.Def_actuarial_msTwoStep

namespace ActuarialValuation

theorem msTwoStep_row_mass (T U : Fin 3 → Fin 3 → ℝ) (i : Fin 3) (hU : ∀ j, msRowMass U j = 1) : msRowMass (msTwoStep T U) i = msRowMass T i := by sorry

end ActuarialValuation
