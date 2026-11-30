-- Prove2me | Theorems.hex_ba.hex_6b.Thm_BN_mem_configRight_iff
-- name    : BN.mem_configRight_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:55:46.914564+00:00
-- url     : https://prove2.me/theorems/ba6ba634-f0fe-5d24-8bab-fcc253a43931
-- title:
--   BN: mem config Right iff
-- statement:
--   The BN construction uses the mem config Right iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L620-L622
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L620-L622

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.mem_configRight_iff {z : n → Fin 2 → ℝ} {i0 i : n} :
    i ∈ configRight z i0 ↔ i ≠ i0 ∧ 0 ≤ z i 0 := by sorry
