-- Prove2me | Theorems.hex_cb.hex_16.Thm_GlobalTheory_Core_Rk_rkC_le
-- name    : GlobalTheory.Core.Rk.rkC_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:29:14.057143+00:00
-- url     : https://prove2.me/theorems/cb16094e-1a21-5fac-b354-d943ca9eddde
-- title:
--   Rk: rk C le
-- statement:
--   The Rk construction uses the rk C le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L79-L81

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
variable (A : ColumnsAtT R C) (P : PeriodMap R C)

theorem GlobalTheory.Core.Rk.rkC_le : rkC C A P ≤ A.du := by sorry
