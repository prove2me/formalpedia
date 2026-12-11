-- Prove2me | Theorems.hex_96.hex_25.Thm_Golovanov2026ParallelSum_quadratic_zero_residue
-- name    : Golovanov2026ParallelSum.quadratic_zero_residue
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:44:15.009167+00:00
-- url     : https://prove2.me/theorems/96252be1-406d-5955-b092-96add3dc13d6
-- title:
--   Proposition 6.8: quadratic gap family with zero residue
-- statement:
--   In an algebra over a field, if beta inverts n_a + n_c, n_a beta n_c = 0 and n_a^2 = n_c^2, then n_a^2 = n_c^2 = 0, the shifted output is -(eps^2) beta for eps != 0, and the shifted inputs and their sum have the explicit inverses listed.
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Proposition 6.8

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

namespace Golovanov2026ParallelSum

open Matrix

theorem quadratic_zero_residue {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] (na nc β : A)
    (h1 : (na + nc) * β = 1) (h2 : β * (na + nc) = 1) (hν : na * β * nc = 0)
    (hsq : na ^ 2 = nc ^ 2) (ε : 𝕜) (hε : ε ≠ 0) :
    na ^ 2 = 0 ∧ nc ^ 2 = 0 ∧
      (na + algebraMap 𝕜 A ε) * β * (nc - algebraMap 𝕜 A ε) = -(ε ^ 2) • β ∧
      (na + algebraMap 𝕜 A ε) * (ε⁻¹ • 1 - (ε ^ 2)⁻¹ • na) = 1 ∧
      (ε⁻¹ • 1 - (ε ^ 2)⁻¹ • na) * (na + algebraMap 𝕜 A ε) = 1 ∧
      (nc - algebraMap 𝕜 A ε) * (-ε⁻¹ • 1 - (ε ^ 2)⁻¹ • nc) = 1 ∧
      (-ε⁻¹ • 1 - (ε ^ 2)⁻¹ • nc) * (nc - algebraMap 𝕜 A ε) = 1 ∧
      (ε⁻¹ • 1 - (ε ^ 2)⁻¹ • na) + (-ε⁻¹ • 1 - (ε ^ 2)⁻¹ • nc) = -(ε ^ 2)⁻¹ • (na + nc) ∧
      (-(ε ^ 2) • β) * (-(ε ^ 2)⁻¹ • (na + nc)) = 1 ∧
      (-(ε ^ 2)⁻¹ • (na + nc)) * (-(ε ^ 2) • β) = 1 := by sorry

end Golovanov2026ParallelSum
