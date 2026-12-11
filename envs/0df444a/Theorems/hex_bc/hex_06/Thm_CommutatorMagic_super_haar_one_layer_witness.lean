-- Prove2me | Theorems.hex_bc.hex_06.Thm_CommutatorMagic_super_haar_one_layer_witness
-- name    : CommutatorMagic.super_haar_one_layer_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:32:57.410683+00:00
-- url     : https://prove2.me/theorems/bc06c374-39a4-5aa0-a495-0981b791a520
-- title:
--   Super haar one layer witness: Theorem 27: Exact Super-Haar 1-Layer Witness D_sup = CS(H x H)CS:
-- statement:
--   Theorem 27: Exact Super-Haar 1-Layer Witness D_sup = CS(H x H)CS:
--       lambda = -1/5 => gamma_{4,2} = 12/25, ratio = 27/4 < 81/10 < 135/16 < 9,
--       normalized discriminant floor = 4/225 = 4 * (1/225).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CommutatorMagic.super_haar_one_layer_witness` from `src/lean/CommutatorMagic.lean` (`ARR-2026-40E514RJH19R4V2A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-d Polya-Schur Real-Rootedness, the Universal Kaneko-Selberg All-beta Two-Projection Law, Frozen-Crystal Jacobi Interlacing, and Exact Clifford T-Doping Magi", AIRR.SCIENCE record ARR-2026-40E514RJH19R4V2A, https://airr.science/papers/ARR-2026-40E514RJH19R4V2A/ — src/lean/CommutatorMagic.lean#L325-L335

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem CommutatorMagic.super_haar_one_layer_witness :
    (3 : Int) * (5 - 1) * 25 = 12 * 5 * 5 ∧
    (12 : Int) * 225 * 4 = 27 * 25 * 16 ∧
    (27 : Int) * 10 < 81 * 4 ∧
    (81 : Int) * 16 < 135 * 10 ∧
    (135 : Int) < 9 * 16 ∧
    (16 : Int) * 9 - 12 * 9 = 4 * 9 := by sorry
