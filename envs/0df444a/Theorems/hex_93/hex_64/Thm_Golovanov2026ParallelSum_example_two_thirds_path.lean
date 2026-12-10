-- Prove2me | Theorems.hex_93.hex_64.Thm_Golovanov2026ParallelSum_example_two_thirds_path
-- name    : Golovanov2026ParallelSum.example_two_thirds_path
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:46:08.41572+00:00
-- url     : https://prove2.me/theorems/936424f9-51dc-5cf4-822b-cab721a8a2e1
-- title:
--   Example 5.6: an exact two-thirds path
-- statement:
--   For N = E_12 + E_23, C = E_12 + E_31 and X = E_23 + E_31: (N + C)^-1 is as given, Par(N, C) = E_12/2, the path output is the given matrix, its characteristic polynomial is l^3 + (eps^2 - eps^4)/2, det(N + eps X) = eps(1 + eps) and det(C - eps X) = eps(eps - 1).
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Example 5.6

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

namespace Golovanov2026ParallelSum

open Matrix

theorem example_two_thirds_path :
    let N : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
    let C : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 0; 1, 0, 0]
    let X : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 1; 1, 0, 0]
    (N + C)⁻¹ = !![0, 0, 1; 1/2, 0, 0; 0, 1, 0] ∧ parallelSum N C = (1/2 : ℂ) • E 0 1 ∧
      ∀ ε : ℂ, (N + ε • X) * (N + C)⁻¹ * (C - ε • X) =
          !![0, 1/2, 0; 0, 0, -ε - ε ^ 2; ε - ε ^ 2, 0, 0] ∧
        (∀ l : ℂ, (l • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
            (N + ε • X) * (N + C)⁻¹ * (C - ε • X)).det = l ^ 3 + (ε ^ 2 - ε ^ 4) / 2) ∧
        (N + ε • X).det = ε * (1 + ε) ∧ (C - ε • X).det = ε * (ε - 1) := by sorry

end Golovanov2026ParallelSum
