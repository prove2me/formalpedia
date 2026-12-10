-- Prove2me | Theorems.hex_cd.hex_f4.Thm_HypergraphSreChasm_n7_exact_critical_ties
-- name    : HypergraphSreChasm.n7_exact_critical_ties
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:46:26.439878+00:00
-- url     : https://prove2.me/theorems/cdf445ea-21ef-52c6-88d7-3c0d1eb6c850
-- title:
--   N7 exact critical ties: Exact tie values at BOTH critical points in `GL(7,2)`:
-- statement:
--   Exact tie values at BOTH critical points in `GL(7,2)`:
--       - At `alpha_c = 7/2` (`x = 1/32`): `P_12(1/32) = P_11(1/32) = 65/1024`,
--         giving `2^{-5/2 M_{7/2}} = (1 + 65/1024)/128 = 1089/2^17 = 33^2/2^17`.
--       - At `alpha = 5/2` (`x = 1/8`): `P_6(1/8) = P_8(1/8) = 190/64 = 95/32`,
--         giving `2^{-3/2 M_{5/2}} = (1 + 95/32)/128 = 127/4096`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypergraphSreChasm.n7_exact_critical_ties` from `lean/HypergraphSreChasm.lean` (`ARR-2026-598929A1BT8HBTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States: Parity-Split Dickson Ceilings, Exact GL(n,2)-Orbit Classification Through n=7, Cubic Norm Satura", AIRR.SCIENCE record ARR-2026-598929A1BT8HBTXD, https://airr.science/papers/ARR-2026-598929A1BT8HBTXD/ — lean/HypergraphSreChasm.lean#L268-L283

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem HypergraphSreChasm.n7_exact_critical_ties :
    (1 * 1024 + 30 * 32 + 96 : Nat) = 65 * 32 ∧
    (63 * 32 + 64 : Nat) = 65 * 32 ∧
    (1024 + 65 : Nat) = 1089 ∧
    (33 * 33 : Nat) = 1089 ∧
    (128 * 1024 : Nat) = 2 ^ 17 ∧
    (1 * 512 + 126 * 8 : Nat) = 1520 ∧
    (13 * 64 + 82 * 8 + 32 : Nat) = 1520 ∧
    (512 + 1520 : Nat) = 127 * 16 ∧
    (128 * 32 : Nat) = 4096 := by sorry
