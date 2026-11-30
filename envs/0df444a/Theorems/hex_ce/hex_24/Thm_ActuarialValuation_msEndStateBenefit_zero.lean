-- Prove2me | Theorems.hex_ce.hex_24.Thm_ActuarialValuation_msEndStateBenefit_zero
-- name    : ActuarialValuation.msEndStateBenefit_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T13:58:36.602975+00:00
-- url     : https://prove2.me/theorems/ce2457e8-d87d-4851-9607-5feea0147810
-- title:
--   Transition benefits, annual reserve values and profit: msEndStateBenefit_zero
-- statement:
--   No destination-state benefit yields zero actuarial liability. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   B_j=0⇒EPV=0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 305. S. David Promislow, Fundamentals of Actuarial Mathematics, third edition (2015), Chapter 19, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Dickson Hardy Waters (2009), Actuarial Mathematics for Life Contingent Risks, Chapter 8, https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/multiple-state-models/BFEB2CD04A3EA012FCB1C7E3A326E9A0; Buchardt, Møller and Schmidt, Cash flows and policyholder behaviour in the semi-Markov life insurance setup (2015), https://www.tandfonline.com/doi/full/10.1080/03461238.2013.879919. Parent topic: Finite discrete-time nonstationary and duration-dependent multi-state actuarial benefits, transition probabilities, reserve recursion, disability and surrender cashflows. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/multiple-state-models/BFEB2CD04A3EA012FCB1C7E3A326E9A0

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_a3.hex_d2.Def_actuarial_msEndStateBenefit

namespace ActuarialValuation

theorem msEndStateBenefit_zero (p : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → ℝ) (v : ℝ) : msEndStateBenefit p T (fun _ => 0) v = 0 := by sorry

end ActuarialValuation
