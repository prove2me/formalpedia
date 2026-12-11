-- Prove2me | Theorems.hex_9d.hex_a2.Thm_Suzuki2026_pointwise_bias
-- name    : Suzuki2026.pointwise_bias
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:00:56.20975+00:00
-- url     : https://prove2.me/theorems/9da23384-a8ad-5fc3-a80a-6f1179834d91
-- title:
--   Pointwise bias of the canonical code
-- statement:
--   For $n\ge1$, every $x$ and $i$: $\chi_i(x)\operatorname{Tr}(\rho_x^{\rm can}O_i^{\rm can})=\beta_\star$.
-- source:
--   T. Suzuki, Exact Rigidity of Optimal (n,n-1) Quantum Random Access Codes, arXiv:2612.05055v1 (2026), Section 2.3 and Appendix (canonical pointwise bias)

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

namespace Suzuki2026

open Matrix

theorem pointwise_bias {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (x : Bits n) :
    chi i x * (rhoCan x * OCan i).trace = betaStar n := by sorry

end Suzuki2026
