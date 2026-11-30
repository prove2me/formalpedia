-- Prove2me | Theorems.hex_c3.hex_46.Thm_BN_sum_comp_injective
-- name    : BN.sum_comp_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:11:57.382426+00:00
-- url     : https://prove2.me/theorems/c346ad9f-82c9-559f-b662-29333c37aed0
-- title:
--   BN: sum comp injective
-- statement:
--   The BN construction uses the sum comp injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L424-L456
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L424-L456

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

theorem BN.sum_comp_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι → n) (hσ : Function.Injective σ) (f : n → ℝ)
    (hf : ∀ j, j ∉ Set.range σ → f j = 0) :
    ∑ j : n, f j = ∑ a : ι, f (σ a) := by sorry
