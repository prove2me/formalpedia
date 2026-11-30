-- Prove2me | Theorems.hex_cf.hex_72.Thm_GlobalTheory_Core_Rk_colTo_succ
-- name    : GlobalTheory.Core.Rk.colTo_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:37:34.715045+00:00
-- url     : https://prove2.me/theorems/cf724125-9ff2-4618-bac0-b50ebe21eb81
-- title:
--   Rk: col To succ
-- statement:
--   The Rk construction uses the col To succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L50-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L50-L50

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions Module
variable {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} (C : ColumnChain R ι hc)

theorem GlobalTheory.Core.Rk.colTo_succ (j : ℕ) : colTo C (j + 1) = (C.Klin j).comp (colTo C j) := by sorry
