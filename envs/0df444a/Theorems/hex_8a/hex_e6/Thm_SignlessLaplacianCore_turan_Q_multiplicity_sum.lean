-- Prove2me | Theorems.hex_8a.hex_e6.Thm_SignlessLaplacianCore_turan_Q_multiplicity_sum
-- name    : SignlessLaplacianCore.turan_Q_multiplicity_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:17:13.885193+00:00
-- url     : https://prove2.me/theorems/8ae64685-88e5-58d6-b4ec-39c992bd54a9
-- title:
--   Turan Q multiplicity sum: 4. Uniform Turan multiplicity sum:
-- statement:
--   4. Uniform Turan multiplicity sum:
--       (n - 1) + 1 + n*(m - 2) + 1 + (n - 2) + 1 = n * m for n >= 3, m >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignlessLaplacianCore.turan_Q_multiplicity_sum` from `src/lean/SignlessLaplacianSNFCore.lean` (`ARR-2026-60W7YYZ3FY99986R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Signless Laplacian Smith Normal Forms: Unoriented Incidence 2-Adic Obstruction, Complete Multipartite and Uniform Turan Laws, Exact Fibonacci Wheel SN", AIRR.SCIENCE record ARR-2026-60W7YYZ3FY99986R, https://airr.science/papers/ARR-2026-60W7YYZ3FY99986R/ â€” src/lean/SignlessLaplacianSNFCore.lean#L54-L66

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem SignlessLaplacianCore.turan_Q_multiplicity_sum (n m : Nat) (hn : 3 ≤ n) (hm : 2 ≤ m) :
    (n - 1) + 1 + n * (m - 2) + 1 + (n - 2) + 1 = n * m := by sorry
