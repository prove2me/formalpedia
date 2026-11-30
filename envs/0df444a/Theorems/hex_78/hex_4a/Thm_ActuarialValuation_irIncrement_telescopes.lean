-- Prove2me | Theorems.hex_78.hex_4a.Thm_ActuarialValuation_irIncrement_telescopes
-- name    : ActuarialValuation.irIncrement_telescopes
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:03:34.059345+00:00
-- url     : https://prove2.me/theorems/784aca6d-362e-4ea6-93fe-1edb8505521a
-- title:
--   Incremental triangles and cumulative development: irIncrement_telescopes
-- statement:
--   Incremental and cumulative paid claim triangles reconcile exactly. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   C_{i,j}=\sum_{k=0}^{j}X_{i,k},\quad U_i=C_{i,j}f_j
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 382. Institute and Faculty of Actuaries, High-level Methods for Incorporating Changing Inflation into Claims Reserve Estimates, https://vle.actuaries.org.uk/pluginfile.php/168696/mod_resource/content/1/Reserving%20During%20Volatile%20Inflation%20v1.9.pdf; IFoA Claims Reserving report, https://www.actuaries.org.uk/system/files/documents/pdf/0353-0413.pdf. Parent topic: Inflation-adjusted incremental triangle with calendar-year indices, de-inflation, development and reinflation; claim-frequency and average-cost ultimate reserve reconciliation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuaries.org.uk/system/files/documents/pdf/0353-0413.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_f4.hex_42.Def_actuarial_irIncrement
import Definitions.hex_07.hex_c2.Def_actuarial_irCumulative

namespace ActuarialValuation

theorem irIncrement_telescopes (row : ℕ → ℝ) (n : ℕ) : irCumulative (irIncrement row) n=row n-row 0 := by sorry

end ActuarialValuation
