-- Prove2me | Theorems.hex_a1.hex_46.Thm_PositivityTheory_EqVol_fundFor_iff
-- name    : PositivityTheory.EqVol.fundFor_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:56:59.447132+00:00
-- url     : https://prove2.me/theorems/a1464ab7-0567-5e7b-b533-22b88f76d460
-- title:
--   Eq Vol: fund For iff
-- statement:
--   The Eq Vol construction uses the fund For iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/SameUpToScalars.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/SameUpToScalars.lean#L22-L24

import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
import Definitions.hex_1c.hex_82.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_SameUpToScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.L2DbarEstimates
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem PositivityTheory.EqVol.fundFor_iff (X : Data E r) (x0 : Frame X.Ψ r) (FF : Set (V (nd X))) :
    FundFor X X.Γ x0 FF ↔ IsFundSet X x0 FF := by sorry
