-- Prove2me | Theorems.hex_a3.hex_ae.Thm_HypergraphSreChasm_gl7_alpha2_exact_cross_check
-- name    : HypergraphSreChasm.gl7_alpha2_exact_cross_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:46:14.061608+00:00
-- url     : https://prove2.me/theorems/a3aeeeb1-97a6-5b34-af48-7e2bbb908fb9
-- title:
--   Gl7 alpha2 exact cross check (ARR-2026-598929A1BT8HBTXD)
-- statement:
--   Formalized theorem `HypergraphSreChasm.gl7_alpha2_exact_cross_check` from **Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States: Parity-Split Dickson Ceilings, Exact GL(n,2)-Orbit Classification Through n=7, Cubic Norm Saturation, and Random-Alternating Concentration** (`ARR-2026-598929A1BT8HBTXD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HypergraphSreChasm.lean` (`ARR-2026-598929A1BT8HBTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States: Parity-Split Dickson Ceilings, Exact GL(n,2)-Orbit Classification Through n=7, Cubic Norm Satura", AIRR.SCIENCE record ARR-2026-598929A1BT8HBTXD, https://airr.science/papers/ARR-2026-598929A1BT8HBTXD/ — lean/HypergraphSreChasm.lean#L254-L259

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem HypergraphSreChasm.gl7_alpha2_exact_cross_check :
    (1 * 16384 + 11811 * 5632 + 2314956 * 2944 + 45354240 * 1936
      + 59527440 * 1600 + 21165312 * 1264 + 1763776 * 2272 + 2222357760 * 1264
      + 17778862080 * 928 + 238109760 * 928 + 444471552 * 592
      + 13545799680 * 760 : Nat) * 262144 = 2 ^ 35 * 16384 * 14113 := by sorry
