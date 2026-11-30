-- Prove2me | Theorems.hex_d8.hex_fb.Thm_ActuarialValuation_msSemiStep_zero
-- name    : ActuarialValuation.msSemiStep_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T14:01:16.173596+00:00
-- url     : https://prove2.me/theorems/d8fb7de5-ea2f-46eb-a009-c6263fd76eb1
-- title:
--   Duration-dependent semi-Markov disability and exit valuations: msSemiStep_zero
-- statement:
--   Duration-zero transition probabilities use the entrant's current status with no accrued sojourn period. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   T_ij(0)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 305. S. David Promislow, Fundamentals of Actuarial Mathematics, third edition (2015), Chapter 19, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Dickson Hardy Waters (2009), Actuarial Mathematics for Life Contingent Risks, Chapter 8, https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/multiple-state-models/BFEB2CD04A3EA012FCB1C7E3A326E9A0; Buchardt, Møller and Schmidt, Cash flows and policyholder behaviour in the semi-Markov life insurance setup (2015), https://www.tandfonline.com/doi/full/10.1080/03461238.2013.879919. Parent topic: Finite discrete-time nonstationary and duration-dependent multi-state actuarial benefits, transition probabilities, reserve recursion, disability and surrender cashflows. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/multiple-state-models/BFEB2CD04A3EA012FCB1C7E3A326E9A0

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_28.hex_aa.Def_actuarial_msSemiStep

namespace ActuarialValuation

theorem msSemiStep_zero (T : ℕ → Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : msSemiStep T 0 i j = T 0 i j := by sorry

end ActuarialValuation
