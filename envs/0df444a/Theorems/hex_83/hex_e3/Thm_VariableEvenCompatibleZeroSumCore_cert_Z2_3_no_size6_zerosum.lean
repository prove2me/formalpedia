-- Prove2me | Theorems.hex_83.hex_e3.Thm_VariableEvenCompatibleZeroSumCore_cert_Z2_3_no_size6_zerosum
-- name    : VariableEvenCompatibleZeroSumCore.cert_Z2_3_no_size6_zerosum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:34:37.596255+00:00
-- url     : https://prove2.me/theorems/83e34e72-a34b-5039-af75-331492347ace
-- title:
--   Cert Z2 3 no size6 zerosum: Decidable certificate 1: Direct check that EVERY 6-element subset of Z_2^3 (i.e. removing
-- statement:
--   Decidable certificate 1: Direct check that EVERY 6-element subset of Z_2^3 (i.e. removing
--   any two distinct elements a != b from Fin 8) has nonzero XOR sum (certifying (6,6,4) is
--   impossible in Z_2^4 and Z_2^2 x Z_4 at h = (0,0,2)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariableEvenCompatibleZeroSumCore.cert_Z2_3_no_size6_zerosum` from `src/lean/VariableEvenCompatibleZeroSumCore.lean` (`ARR-2026-54S4DN3GFX947RB8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Variable-Size Even Involution-Compatible Zero-Sum Partitions of Finite Abelian Groups", AIRR.SCIENCE record ARR-2026-54S4DN3GFX947RB8, https://airr.science/papers/ARR-2026-54S4DN3GFX947RB8/ (DOI: 10.5281/zenodo.24731620) â€” src/lean/VariableEvenCompatibleZeroSumCore.lean#L319-L326

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem VariableEvenCompatibleZeroSumCore.cert_Z2_3_no_size6_zerosum :
    ∀ a b : Fin 8, a ≠ b →
      ((List.finRange 8).filter (fun x => x ≠ a ∧ x ≠ b)).foldl
        (fun acc x => Nat.xor acc x.val) 0 ≠ 0 := by sorry
