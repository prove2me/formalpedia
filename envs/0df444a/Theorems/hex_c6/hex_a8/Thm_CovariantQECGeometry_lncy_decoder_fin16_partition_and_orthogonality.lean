-- Prove2me | Theorems.hex_c6.hex_a8.Thm_CovariantQECGeometry_lncy_decoder_fin16_partition_and_orthogonality
-- name    : CovariantQECGeometry.lncy_decoder_fin16_partition_and_orthogonality
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:49:58.651173+00:00
-- url     : https://prove2.me/theorems/c6a86da9-4ce2-5022-b238-f0b12af3065f
-- title:
--   Lncy decoder fin16 partition and orthogonality (ARR-2026-79JHQ5H88Q9BFTV5)
-- statement:
--   Formalized theorem `CovariantQECGeometry.lncy_decoder_fin16_partition_and_orthogonality` from **Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry** (`ARR-2026-79JHQ5H88Q9BFTV5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L395-L402

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.lncy_decoder_fin16_partition_and_orthogonality (g : Int) :
    (List.finRange 16 |>.filter (fun i => lncySector i == 0)).length = 2
    ∧ (List.finRange 16 |>.filter (fun i => lncySector i == 1)).length = 2
    ∧ (List.finRange 16 |>.filter (fun i => lncySector i == 2)).length = 8
    ∧ (List.finRange 16 |>.filter (fun i => lncySector i == 3)).length = 4
    ∧ (1 * (1 - g) ^ 2 + (1 - g) ^ 2 * (-1) = 0)
    ∧ ((1 : Int) * 1 + 1 * (-1) = 0) := by sorry
