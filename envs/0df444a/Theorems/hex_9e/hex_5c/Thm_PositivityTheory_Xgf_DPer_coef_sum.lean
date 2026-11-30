-- Prove2me | Theorems.hex_9e.hex_5c.Thm_PositivityTheory_Xgf_DPer_coef_sum
-- name    : PositivityTheory.Xgf.DPer.coef_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:56:26.533912+00:00
-- url     : https://prove2.me/theorems/9e5c63f2-703a-516b-9c1f-355479858534
-- title:
--   DPer: coef sum
-- statement:
--   The DPer construction uses the coef sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/EqZeroOfCoef.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/EqZeroOfCoef.lean#L22-L25

import Definitions.hex_e0.hex_b4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DTrans
import Definitions.hex_93.hex_dc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_EqZeroOfCoef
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)
variable {Ix : Type} [Fintype Ix] (x : Ix → D.La) (hx : LinearIndependent (𝓞 E) x) (n : ℕ)
  (hn : ∀ y : D.La, n • y ∈ Submodule.span (𝓞 E) (Set.range x))

theorem PositivityTheory.Xgf.DPer.coef_sum (y : D.La) : ∑ m, coef D x hx n hn y m • x m = n • y := by sorry
