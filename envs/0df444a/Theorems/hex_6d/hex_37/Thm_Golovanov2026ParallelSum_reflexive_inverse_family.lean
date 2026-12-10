-- Prove2me | Theorems.hex_6d.hex_37.Thm_Golovanov2026ParallelSum_reflexive_inverse_family
-- name    : Golovanov2026ParallelSum.reflexive_inverse_family
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:46:21.178611+00:00
-- url     : https://prove2.me/theorems/6d37b295-5a75-5bd6-b2bf-09d4049c8f3b
-- title:
--   Section 7: the reflexive-inverse family S_delta
-- statement:
--   For T = [[0, 1/2, 0], [0, 1, 0], [0, 0, 0]] and S_delta = (2 - 2 delta) E_21 + delta E_22: T S T = T, S T S = S, S^2 = delta S, det(z I - S) = z^2 (z - delta), and S (1, 2, 0) = (0, 2, 0).
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Section 7, the S_delta paragraph after Proposition 7.2

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

namespace Golovanov2026ParallelSum

open Matrix

theorem reflexive_inverse_family (δ : ℂ) :
    let T : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1/2, 0; 0, 1, 0; 0, 0, 0]
    let S : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 2 - 2 * δ, δ, 0; 0, 0, 0]
    T * S * T = T ∧ S * T * S = S ∧ S * S = δ • S ∧
      (∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - S).det = z ^ 2 * (z - δ)) ∧
      S *ᵥ ![1, 2, 0] = ![0, 2, 0] := by sorry

end Golovanov2026ParallelSum
