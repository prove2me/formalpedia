-- Prove2me | Theorems.hex_a3.hex_0e.Thm_GlobalTheory_SW_DblPair_dblT_left
-- name    : GlobalTheory.SW.DblPair.dblT_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:35:09.599816+00:00
-- url     : https://prove2.me/theorems/a30e264f-0e41-5952-b592-8e761a058659
-- title:
--   Dbl Pair: dbl T left
-- statement:
--   The Dbl Pair construction uses the dbl T left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L223-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L223-L233

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MapConjInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblPair
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.SW.DblPair.dblT_left : Matrix.fromBlocks ((2 : E)⁻¹ • (1 : Matrix (Fin r) (Fin r) E)) (-((2 : E)⁻¹ • 1))
    ((2 * (X.κ0 / 4))⁻¹ • X.Gm⁻¹) ((2 * (X.κ0 / 4))⁻¹ • X.Gm⁻¹) * dblT X = 1 := by sorry
