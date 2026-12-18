-- Prove2me | Theorems.hex_74.hex_20.Thm_sudoku16_xor_weight55_trace_cnf_unsat
-- name    : sudoku16_xor_weight55_trace_cnf_unsat
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T20:37:26.693699+00:00
-- url     : https://prove2.me/theorems/74201945-6980-5646-8864-230bd7b986fc
-- title:
--   Unsatisfiability of the weight-55 two-cell trace CNF
-- statement:
--   No truth assignment satisfies all 136,368 clauses of the fixed weight-55 formula. The clause indices and literal order agree with the ASCII DIMACS instance with SHA-256 `96049487ac4ea400d289f4f2c5aea7b24dbceef02a4fdcb591cf66721576e99f`. An independently checked ordered-RUP refutation ends in the empty clause. This problem asks for the Lean proof of unsatisfiability of the explicit Std.Sat.CNF value.
--
--   The source appendix to submission c3f44e16-276e-4239-afc4-23fb38b9f5ca reproduces the locally kernel-checked proof `CertifiedWeight55.unsat`. [Weight-55 four-diagonal bound and proof appendix](https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba)
-- source:
--   Weight-55 sketch 68de669f-5249-4a76-86e0-ce4b72937456, https://prove2.me/theorems/1f924c0d-68e3-5dc0-94ba-bd58e2b9ecea

import Definitions.hex_51.hex_5b.Def_sudoku16_xor_weight55_trace_cnf

theorem sudoku16_xor_weight55_trace_cnf_unsat : Weight55CNF.formula.Unsat := by sorry
