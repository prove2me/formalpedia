-- Prove2me | Theorems.hex_c7.hex_e1.Thm_ColomboGeneralK2_antiPowerPerm_pair_values
-- name    : ColomboGeneralK2.antiPowerPerm_pair_values
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:22:44.823557+00:00
-- url     : https://prove2.me/theorems/c7e12210-f3f4-598a-aefe-d3fd9801cb23
-- title:
--   Colombo General K2: anti Power Perm pair values
-- statement:
--   The recursive permutation has the advertised nested-pair values.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L312-L339
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L312-L339

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.antiPowerPerm_pair_values (s : Nat) :
    (∀ q : Fin s, ((antiPowerPerm s (pairCol s q 0) : Fin (2 * s)) : Nat) = q) ∧
    (∀ q : Fin s, ((antiPowerPerm s (pairCol s q 1) : Fin (2 * s)) : Nat) =
      2 * s - 1 - q) := by sorry
