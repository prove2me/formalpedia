-- Prove2me | Theorems.hex_66.hex_d8.Thm_GlobalTheory_SW_DblPoint_pos_of_upper
-- name    : GlobalTheory.SW.DblPoint.pos_of_upper
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:24:26.301005+00:00
-- url     : https://prove2.me/theorems/66d89cb9-f919-589b-901b-e98329170398
-- title:
--   Dbl Point: pos of upper
-- statement:
--   The Dbl Point construction uses the pos of upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DblZMemHn.lean#L26-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DblZMemHn.lean#L26-L50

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

theorem GlobalTheory.SW.DblPoint.pos_of_upper {x₁ : Frame X.Ψ r} (h₁ : x₁ ∈ X.dom) (x₂ : Frame X.Ψ r) (τ : X.Ψ)
    {w : Fin r → ℂ} (hw : w ≠ 0)
    (h : ∀ a : Fin r, ¬ (a : ℕ) < X.p0 → (aLin X x₁ x₂ τ *ᵥ w) a = 0) :
    0 < (hermC τ.1 X.Gm w w).re := by sorry
