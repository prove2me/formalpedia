-- Prove2me | Theorems.hex_bc.hex_42.Thm_GlobalTheory_T_unitaryChartSectionFrameEntries_hasStrictFDerivAt
-- name    : GlobalTheory.T.unitaryChartSectionFrameEntries_hasStrictFDerivAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:15.023834+00:00
-- url     : https://prove2.me/theorems/bc42befd-54ab-4363-ae4e-459262bdca17
-- title:
--   T: unitary Chart Section Frame Entries has Strict FDeriv At
-- statement:
--   The T construction uses the unitary Chart Section Frame Entries has Strict FDeriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryChartSectionFrameEntriesHasStrictFDerivAtStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryChartSectionFrameEntriesHasStrictFDerivAtStatement.lean#L8-L9

import Mathlib
import Definitions.hex_54.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFrameEntriesHasStrictFDerivAt
import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_fb.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFrameEntriesHasStrictFDerivAtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.SUVol GlobalTheory.RiemConst GlobalTheory.SUChartSection
open scoped ComplexConjugate ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitaryChartSectionFrameEntries_hasStrictFDerivAt : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {x : Frame X.Ψ r}, IsOrth X x → HasStrictFDerivAt (yF X) (dY X) 0 := by sorry
