-- Prove2me | Theorems.hex_78.hex_4e.Thm_PositivityTheory_EqVol_eqVolUnf_of
-- name    : PositivityTheory.EqVol.eqVolUnf_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:32:34.498718+00:00
-- url     : https://prove2.me/theorems/784ec906-3dac-5856-a0e5-53f3b6751509
-- title:
--   Eq Vol: eq Vol Unf of
-- statement:
--   The Eq Vol construction uses the eq Vol Unf of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/InfSpanNeBot.lean#L66-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/InfSpanNeBot.lean#L66-L87

import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_ef.hex_1c.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_LevelIdeal
import Definitions.hex_4d.hex_bc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InfSpanNeBot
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
  ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.PjFree

theorem PositivityTheory.EqVol.eqVolUnf_of (h0 : EqVolTr) (h1 : UnfLat) (h2 : UnfSign) (h3 : UnfLevelIn) (h4 : UnfBlock) (h5 : ScalarOfBlock)
    (h6 : OrbitsOfIncl)
    (h7 : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (l : Level H),
      Neat (IsCMField.complexConj E) l.Mb) : EqVolUnf := by sorry
