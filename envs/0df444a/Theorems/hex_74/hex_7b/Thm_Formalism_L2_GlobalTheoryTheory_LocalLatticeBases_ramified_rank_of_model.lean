-- Prove2me | Theorems.hex_74.hex_7b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_rank_of_model
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_rank_of_model
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:43:36.920679+00:00
-- url     : https://prove2.me/theorems/747bf10d-aafb-51bd-a002-b8f02662f191
-- title:
--   Local Lattice Bases: ramified rank of model
-- statement:
--   The Local Lattice Bases construction uses the ramified rank of model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedRankEqFinrank.lean#L104-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedRankEqFinrank.lean#L104-L118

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_rank_of_model (M : FreeRankModel A) (hT : 3 ≤ A.T) :
    haveI := A.Mu0_fd
    (A.du : ℚ) = (Module.finrank ℂ A.Mu0 : ℚ) * (1 - 1 / ((A.T : ℚ) - 1)) ^ R.f := by sorry
