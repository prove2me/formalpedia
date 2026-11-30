-- Prove2me | Theorems.hex_5c.hex_ad.Thm_GlobalTheory_SW_DiagSplit_pair_sub_right
-- name    : GlobalTheory.SW.DiagSplit.pair_sub_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:44:41.800955+00:00
-- url     : https://prove2.me/theorems/5cad087a-1803-533d-9b1b-bb2a72b9e596
-- title:
--   Diag Split: pair sub right
-- statement:
--   The Diag Split construction uses the pair sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledLatticeSplit.lean#L113-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledLatticeSplit.lean#L113-L114

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledLatticeSplit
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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DiagSplit
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
variable [IsCMField E]

theorem GlobalTheory.SW.DiagSplit.pair_sub_right (x y y' : Fin r → E) : pair x (y - y') = pair x y - pair x y' := by sorry
