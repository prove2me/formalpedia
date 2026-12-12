-- Prove2me | Theorems.hex_4f.hex_fa.Thm_OV82_witness_n14_n15_deficit
-- name    : OV82.witness_n14_n15_deficit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:37:50.14664+00:00
-- url     : https://prove2.me/theorems/4ffa0abe-2b78-506b-9657-a49b42250ef3
-- title:
--   Witness n14 n15 deficit: Kernel verification of the `n = 15` palindromic deficit-3 witness and its `n = 14` deficit-2 restriction
-- statement:
--   Kernel verification of the `n = 15` palindromic deficit-3 witness and its `n = 14` deficit-2 restriction.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV82.witness_n14_n15_deficit` from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1641-L1649

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.witness_n14_n15_deficit :
    (let r14 := pascalRow 14
     let r15 := pascalRow 15
     checkRowMoment r14 0 [4, 5, 8, 9] &&
     checkRowMoment r14 1 [4, 5, 8, 9] &&
     checkRowMoment r15 0 [5, 6, 9, 10] &&
     checkRowMoment r15 1 [5, 6, 9, 10] &&
     checkRowMoment r15 2 [5, 6, 9, 10]) = true := by sorry
