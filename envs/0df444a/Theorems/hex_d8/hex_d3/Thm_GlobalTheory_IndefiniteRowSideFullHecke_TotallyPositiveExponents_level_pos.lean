-- Prove2me | Theorems.hex_d8.hex_d3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TotallyPositiveExponents_level_pos
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents.level_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:39:50.868143+00:00
-- url     : https://prove2.me/theorems/d8d37aa3-3a49-588f-8e3d-f0e3876b8d0f
-- title:
--   Totally Positive Exponents: level pos
-- statement:
--   The Totally Positive Exponents construction uses the level pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/TotallyPositiveExponents.lean#L127-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/TotallyPositiveExponents.lean#L127-L127

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_bd.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaWeightHeightConstants
import Definitions.hex_10.hex_c3.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TotallyPositiveExponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField Matrix
open scoped ComplexOrder
variable {R : Ranks}
variable {H : Host R} {n : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents.level_pos (H : Host R) : 0 < level H := by sorry
