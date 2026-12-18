-- Prove2me | Theorems.hex_5b.hex_c9.Thm_InfoCausalityGW_eq_A18
-- name    : InfoCausalityGW.eq_A18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:55.244344+00:00
-- url     : https://prove2.me/theorems/5bc9e2f2-0739-5b1d-b651-0f50c67e5220
-- title:
--   Eq. (A18) — I_mm22(P) ≤ 1/m on GW_{m−2}
-- statement:
--   For every $P\in GW_{m-2}$ in the $(m,m,2,2)$ scenario, $I_{mm22}(P)\le1/m$ (the optimality of $P_m$ for the $I_{mm22}$ functional).
--
--   Differences from the source:
--   - encoding: P ∈ GW_{m−2} (m implicit) → hypothesis 2 ≤ m; reason: GW_{m−2} needs m − 2 ≥ 0; same instances as the paper's (m, m, 2, 2) scenarios with GW_{m−2} defined
--   - encoding: inputs x, y ∈ {1, …, m} (Sec. IV) → inputs Fin m, index i read as the label i + 1; reason: relabelling; same instances
-- source:
--   arXiv:2610.06604v1, Eq. (A18), p. 16

import Mathlib
import Definitions.hex_cb.hex_da.Def_InfoCausalityGW_Ghostworld
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Eq. (A18)** (arXiv:2610.06604v1, p. 16): for every `P ∈ GW_{m−2}` in the `(m, m, 2, 2)`
scenario, `I_mm22(P) ≤ 1/m` (the optimality of `P_m` for `I_mm22` over `GW_{m−2}`). -/
theorem eq_A18 (m : ℕ) (hm : 2 ≤ m) (P : Behavior (Fin m) (Fin m) (Fin 2) (Fin 2))
    (hP : P ∈ (GW (m - 2) : Set (Behavior (Fin m) (Fin m) (Fin 2) (Fin 2)))) :
    Imm22 m P ≤ 1 / m := by sorry

end InfoCausalityGW
