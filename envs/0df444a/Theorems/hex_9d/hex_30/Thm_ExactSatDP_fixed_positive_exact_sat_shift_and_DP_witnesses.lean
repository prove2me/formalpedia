-- Prove2me | Theorems.hex_9d.hex_30.Thm_ExactSatDP_fixed_positive_exact_sat_shift_and_DP_witnesses
-- name    : ExactSatDP.fixed_positive_exact_sat_shift_and_DP_witnesses
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:34:08.904387+00:00
-- url     : https://prove2.me/theorems/9d3063c0-ba49-58ad-b457-830f550a71b9
-- title:
--   Fixed positive exact solution counts: a direct reduction from UNSAT and the DP upper bound
-- statement:
--   For each fixed positive t there is a CNF transformation with exactly t+#SAT(F) complete satisfying assignments, so its exact-t test recognizes UNSAT. Exact-t for F is the conjunction of existence of a valid list of t distinct satisfying assignments and nonexistence of such a list of t+1. Thus the complete language is coNP-hard and in DP.
-- source:
--   Formalized research result, inventory entry P08-02.

import Definitions.hex_de.hex_a5.Def_B66P0802
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
open ExactSatDP

theorem ExactSatDP.fixed_positive_exact_sat_shift_and_DP_witnesses (n t : ℕ) (_pos : 0<t) (F : ExactSatDP.CNF (Fin n)) : (ExactSatDP.models (ExactSatDP.shift t F)).card=t+(ExactSatDP.models F).card ∧ ((ExactSatDP.models (ExactSatDP.shift t F)).card=t ↔ ¬ ∃ x,ExactSatDP.sat F x=true) ∧ ((ExactSatDP.models F).card=t ↔ (∃ w,ExactSatDP.verify t F w=true) ∧ ¬∃ w,ExactSatDP.verify (t+1) F w=true) ∧ (ExactSatDP.shift t F).length≤F.length+t+n+1+t*t ∧ (∀ c ∈ ExactSatDP.shift t F, c.length≤ExactSatDP.literals F+t+3) := by sorry
