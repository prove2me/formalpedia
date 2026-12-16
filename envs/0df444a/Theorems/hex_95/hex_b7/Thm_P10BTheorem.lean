-- Prove2me | Theorems.hex_95.hex_b7.Thm_P10BTheorem
-- name    : P10BTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T00:12:44.370944+00:00
-- url     : https://prove2.me/theorems/95b74d92-4485-5afc-87c0-2597ff0101ba
-- title:
--   One-sided Fourier support verification and constructive FBDD equivalence
-- statement:
--   Given distinct candidate Walsh characters for one free binary decision diagram, signed diagram moments recover their coefficients. A finite discrepancy test passes exactly if the diagram has an expansion on that list. In that case the coefficients are unique, and the same list suffices to compare with any other such diagram or return a disagreeing assignment. No support information about the second diagram is required.
-- source:
--   P10, 20261206T122115Z.

import Definitions.hex_2c.hex_ce.Def_P10BResult

theorem P10BTheorem : ProductBDD.OneSided := by sorry
