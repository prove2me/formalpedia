-- Prove2me | Theorems.hex_8a.hex_29.Thm_BN_gram_rotateTo
-- name    : BN.gram_rotateTo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:18:41.058211+00:00
-- url     : https://prove2.me/theorems/8a29f731-18a8-5b1c-a8e7-9113b131aa37
-- title:
--   BN: gram rotate To
-- statement:
--   The BN construction uses the gram rotate To property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L574-L577
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L574-L577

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

theorem BN.gram_rotateTo (u : Fin 2 → ℝ) (hu : u ⬝ᵥ u = 1) (z : n → Fin 2 → ℝ) :
    gram (fun i => rotateTo u (z i)) = gram z := by sorry
