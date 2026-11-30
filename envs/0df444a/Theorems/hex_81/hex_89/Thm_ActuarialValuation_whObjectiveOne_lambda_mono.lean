-- Prove2me | Theorems.hex_81.hex_89.Thm_ActuarialValuation_whObjectiveOne_lambda_mono
-- name    : ActuarialValuation.whObjectiveOne_lambda_mono
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T10:20:10.034381+00:00
-- url     : https://prove2.me/theorems/818915a7-0b68-43d5-9ccd-19ae8170be07
-- title:
--   Composite graduation objective and invariance: whObjectiveOne_lambda_mono
-- statement:
--   Increasing smoothing penalty weight cannot lower objective at a fixed fitted curve. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   \lambda_1\le\lambda_2\Rightarrow J(\lambda_1)\le J(\lambda_2)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 156. Casualty Actuarial Society (1968), Proceedings of the Casualty Actuarial Society Volume LV, Graduation section, https://www.casact.org/sites/default/files/database/proceed_proceed68_1968.pdf; Nels M. Valerius, Notes on Whittaker-Henderson Formula A, Proceedings of the Casualty Actuarial Society LIV (1967), p. 218, https://www.casact.org/sites/default/files/database/proceed_proceed67_67218.pdf. Parent topic: Actuarial graduation of crude mortality estimates, exposure-weighted data fidelity, first and second order finite difference roughness penalties. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.casact.org/sites/default/files/database/proceed_proceed68_1968.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_57.hex_68.Def_actuarial_whObjectiveOne

namespace ActuarialValuation

theorem whObjectiveOne_lambda_mono (fit smooth l1 l2 : ℝ) (hs : 0 ≤ smooth) (h : l1 ≤ l2) : whObjectiveOne fit smooth l1 ≤ whObjectiveOne fit smooth l2 := by sorry

end ActuarialValuation
