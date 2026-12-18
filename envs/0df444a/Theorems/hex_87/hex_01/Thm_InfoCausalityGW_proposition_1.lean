-- Prove2me | Theorems.hex_87.hex_01.Thm_InfoCausalityGW_proposition_1
-- name    : InfoCausalityGW.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:10.419656+00:00
-- url     : https://prove2.me/theorems/87010f1c-07f5-5a08-860f-b6cf1f8d0b0c
-- title:
--   Proposition 1 — P_m ∈ GW_{m−2} and I_mm22(P_m) = 1/m
-- statement:
--   For every $m\ge2$, the behaviour $P_m$ of (40) in the $(m,m,2,2)$ Bell scenario belongs to $GW_{m-2}$ and attains $I_{mm22}(P_m)=1/m$.
--
--   Differences from the source:
--   - encoding: inputs x, y ∈ {1, …, m} (Sec. IV) → inputs Fin m, index i read as the label i + 1; reason: relabelling; same instances
-- source:
--   arXiv:2610.06604v1, Proposition 1, p. 8

import Mathlib
import Definitions.hex_cb.hex_da.Def_InfoCausalityGW_Ghostworld
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Proposition 1** (arXiv:2610.06604v1, p. 8). For every `m ≥ 2`, the behaviour `P_m` of (40) in
the `(m, m, 2, 2)` Bell scenario belongs to `GW_{m−2}` and attains `I_mm22(P_m) = 1/m`. -/
theorem proposition_1 (m : ℕ) (hm : 2 ≤ m) :
    Pm m ∈ (GW (m - 2) : Set (Behavior (Fin m) (Fin m) (Fin 2) (Fin 2))) ∧
    Imm22 m (Pm m) = 1 / m := by sorry

end InfoCausalityGW
