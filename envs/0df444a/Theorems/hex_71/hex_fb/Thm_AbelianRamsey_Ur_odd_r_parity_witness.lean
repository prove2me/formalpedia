-- Prove2me | Theorems.hex_71.hex_fb.Thm_AbelianRamsey_Ur_odd_r_parity_witness
-- name    : AbelianRamsey.Ur_odd_r_parity_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:20:43.710021+00:00
-- url     : https://prove2.me/theorems/71fb11de-0469-5b19-81fd-9db93e177515
-- title:
--   Ur odd r parity witness: **Theorem 6.3 (Exact Odd-`r` Parity Obstruction Witness):**
-- statement:
--   **Theorem 6.3 (Exact Odd-`r` Parity Obstruction Witness):**
--       For every odd `r = 2*a + 1 ≥ 5`, starting at `i = a * (2*a + 3)` with block length `m = 2*a - 1`,
--       EVERY one of the `r` consecutive `m`-blocks of `U_r^∞` has weight `1`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AbelianRamsey.Ur_odd_r_parity_witness` from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L1253-L1454

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.Ur_odd_r_parity_witness (a : Nat) (ha : 2 ≤ a) :
    let r := 2 * a + 1
    let i := a * (2 * a + 3)
    let m := 2 * a - 1
    ∀ j, j < r → blockWt (UrS r) (i + j * m) m = 1 := by sorry
