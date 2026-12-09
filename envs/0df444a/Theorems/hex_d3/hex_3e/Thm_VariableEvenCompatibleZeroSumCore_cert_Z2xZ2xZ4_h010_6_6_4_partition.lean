-- Prove2me | Theorems.hex_d3.hex_3e.Thm_VariableEvenCompatibleZeroSumCore_cert_Z2xZ2xZ4_h010_6_6_4_partition
-- name    : VariableEvenCompatibleZeroSumCore.cert_Z2xZ2xZ4_h010_6_6_4_partition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:34:49.174236+00:00
-- url     : https://prove2.me/theorems/d33eb39a-30ee-5c3d-8bc3-ca575eade6f0
-- title:
--   Cert Z2x Z2x Z4 h010 6 6 4 partition (ARR-2026-54S4DN3GFX947RB8)
-- statement:
--   Formalized theorem `VariableEvenCompatibleZeroSumCore.cert_Z2xZ2xZ4_h010_6_6_4_partition` from **Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups** (`ARR-2026-54S4DN3GFX947RB8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L357-L363

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.cert_Z2xZ2xZ4_h010_6_6_4_partition :
    z224_b1.length = 6 ∧ z224_b2.length = 6 ∧ z224_b3.length = 4 ∧
    z224_sum z224_b1 = (0, 0, 0) ∧ z224_sum z224_b2 = (0, 0, 0) ∧ z224_sum z224_b3 = (0, 0, 0) ∧
    z224_h_compat z224_b1 = true ∧ z224_h_compat z224_b2 = true ∧ z224_h_compat z224_b3 = true ∧
    z224_all_elems.all (fun x => (z224_b1 ++ z224_b2 ++ z224_b3).contains x) = true ∧
    (z224_b1 ++ z224_b2 ++ z224_b3).length = 16 := by sorry
