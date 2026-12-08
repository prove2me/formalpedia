-- Prove2me | Theorems.hex_6a.hex_b6.Thm_RRV16_theorem_5_1
-- name    : RRV16.theorem_5_1
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-08T18:27:57.575657+00:00
-- url     : https://prove2.me/theorems/6ab68af0-cf12-5540-9ef9-bd3a0d48ad9f
-- title:
--   Theorem 5.1 — Advanced privacy filter
-- statement:
--   Fix a global budget $E>0$ and $0<\delta<1/e$. At each proposed step, compute Equation (6) using the proposed prefix and $x=E^2/(28.04\log(1/\delta))$. Halt if the bound exceeds $E$. Under each world, the resulting transcript exceeds $E$ in absolute privacy loss with probability at most $\delta$.
-- source:
--   Rogers, Roth, Ullman and Vadhan, arXiv:1605.08294v3, §5, Theorem 5.1, Equation (6). https://arxiv.org/pdf/1605.08294

import Definitions.hex_43.hex_83.Def_RRV16_Interaction
import Definitions.hex_58.hex_5f.Def_RRV16_Bounds

namespace RRV16

theorem theorem_5_1 (k : ℕ) (E δ : ℝ) (hE : 0 < E) (hδ : 0 < δ)
    (hδ' : δ < 1 / Real.exp 1) : IsFilter k E δ (filterAllows E δ) := by sorry

end RRV16
