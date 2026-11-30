-- Prove2me | Theorems.hex_51.hex_e7.Thm_GlobalTheory_SW_DblPoint_posDef_imH
-- name    : GlobalTheory.SW.DblPoint.posDef_imH
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:43:20.364591+00:00
-- url     : https://prove2.me/theorems/51e7844e-d1d4-57d1-886a-6441db9fde31
-- title:
--   Dbl Point: pos Def im H
-- statement:
--   The Dbl Point construction uses the pos Def im H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DblZMemHn.lean#L136-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DblZMemHn.lean#L136-L157

import Mathlib
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
variable {X}

theorem GlobalTheory.SW.DblPoint.posDef_imH {N : ℕ} {Z : Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ v : Fin N → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ Z *ᵥ v).im) : (imH Z).PosDef := by sorry
