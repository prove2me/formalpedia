-- Prove2me | Theorems.hex_7e.hex_53.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_rank_mul
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_rank_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:49:10.871334+00:00
-- url     : https://prove2.me/theorems/7e53a672-5fa5-5bf7-8be8-43895366f89b
-- title:
--   Local Lattice Bases: ramified rank mul
-- statement:
--   The Local Lattice Bases construction uses the ramified rank mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedRankEqFinrank.lean#L83-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedRankEqFinrank.lean#L83-L102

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_rank_mul (M : FreeRankModel A) :
    haveI := A.Mu0_fd
    A.du * (A.T - 1) ^ R.f = Module.finrank ℂ A.Mu0 * (A.T - 2) ^ R.f := by sorry
