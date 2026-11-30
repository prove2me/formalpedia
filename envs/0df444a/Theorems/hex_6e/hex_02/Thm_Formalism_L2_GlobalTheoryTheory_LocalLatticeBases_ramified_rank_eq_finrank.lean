-- Prove2me | Theorems.hex_6e.hex_02.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_rank_eq_finrank
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_rank_eq_finrank
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:22:36.453154+00:00
-- url     : https://prove2.me/theorems/6e023c68-71c8-5f3f-823b-9dda117a9228
-- title:
--   Local Lattice Bases: ramified rank eq finrank
-- statement:
--   The Local Lattice Bases construction uses the ramified rank eq finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedRankEqFinrank.lean#L64-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedRankEqFinrank.lean#L64-L79

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_44.hex_5f.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_MulSingleMulApplySelf
import Definitions.hex_17.hex_91.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedRankEqFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions
variable {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc}
attribute [instance] FreeRankModel.grp FreeRankModel.finH FreeRankModel.finX FreeRankModel.act
variable (A : ColumnsAtT R C)
open Classical

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_rank_eq_finrank (M : FreeRankModel A) :
    A.du = Module.finrank ℂ (Formalism.LogVandermondeBounds.product_first_zeroth_parts.ramSub A.vT M.H M.X ℂ) := by sorry
