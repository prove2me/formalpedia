-- Prove2me | Theorems.hex_7d.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_mem_ramified_iff_model
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.mem_ramified_iff_model
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:34:20.180125+00:00
-- url     : https://prove2.me/theorems/7db0d8b7-b723-5b73-9299-c422fa6c4a55
-- title:
--   Local Lattice Bases: mem ramified iff model
-- statement:
--   The Local Lattice Bases construction uses the mem ramified iff model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedRankEqFinrank.lean#L43-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedRankEqFinrank.lean#L43-L61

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.mem_ramified_iff_model (M : FreeRankModel A) (φ : A.Mu0) :
    (φ : C.cls 0 → C.Y 0 → ℂ) ∈ A.Mram ↔ M.E φ ∈ Formalism.LogVandermondeBounds.product_first_zeroth_parts.ramSub A.vT M.H M.X ℂ := by sorry
