-- Prove2me | Theorems.hex_d8.hex_4c.Thm_PositivityTheory_Xgf_DPer_per_apply
-- name    : PositivityTheory.Xgf.DPer.per_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:24:06.213315+00:00
-- url     : https://prove2.me/theorems/d84ce935-f495-5c83-9682-12c18c61783d
-- title:
--   DPer: per apply
-- statement:
--   The DPer construction uses the per apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/CoefZeroOfPer.lean#L55-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/CoefZeroOfPer.lean#L55-L55

import Definitions.hex_93.hex_dc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_EqZeroOfCoef
import Definitions.hex_2d.hex_95.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_PureTypeLatticesOrthogonal
import Definitions.hex_61.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEqSmulOfFinrankOne
import Definitions.hex_64.hex_0c.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_CoefZeroOfPer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.DPer
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {g : ℕ} {ty : Fin g → (E →+* ℂ)} {p q : ℕ} (hty : IsTypeFn H p q ty)
variable {D : Datum H} (c : D.La →ₗ[𝓞 E] (Fin p ⊕ Fin q →₀ 𝓞 E)) (n : ℕ)

theorem PositivityTheory.Xgf.DPer.per_apply (y : D.La) (k : Fin g) : per hty c n y k = ty k ((c y (blk hty k) : 𝓞 E) : E) / n := by sorry
