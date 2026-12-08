-- Prove2me | Theorems.hex_bb.hex_65.Thm_BootstrapPercolationCore_lt_two_pow
-- name    : BootstrapPercolationCore.lt_two_pow
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:40:55.344842+00:00
-- url     : https://prove2.me/theorems/bb652350-0741-5b36-ba33-b105b3d2618b
-- title:
--   Lt two pow: Helper: n < 2^n for every n in Nat
-- statement:
--   Helper: n < 2^n for every n in Nat.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BootstrapPercolationCore.lt_two_pow` from `lean/BootstrapPercolationCore.lean` (`ARR-2026-6J82K19XZT9GTR9V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Tower Transition, d-Closed Barrier, and Outward-Witness Certificates for Majority Bootstrap Percolation", AIRR.SCIENCE record ARR-2026-6J82K19XZT9GTR9V, https://airr.science/papers/ARR-2026-6J82K19XZT9GTR9V/ (DOI: 10.5281/zenodo.24651593) â€” lean/BootstrapPercolationCore.lean#L152-L158

import Definitions.hex_9a.hex_5b.Def_BootstrapPercolationCore_9GTR9V

open BootstrapPercolationCore

theorem BootstrapPercolationCore.lt_two_pow (n : Nat) : n < 2 ^ n := by sorry
