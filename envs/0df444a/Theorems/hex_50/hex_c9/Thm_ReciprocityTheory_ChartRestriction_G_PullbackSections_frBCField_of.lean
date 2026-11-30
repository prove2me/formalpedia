-- Prove2me | Theorems.hex_50.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_frBCField_of
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.frBCField_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:46:25.343476+00:00
-- url     : https://prove2.me/theorems/50c96e92-a19f-5058-90e0-a9681acd07f5
-- title:
--   Pullback Sections: fr BCField of
-- statement:
--   The Pullback Sections construction uses the fr BCField of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/FrBCField.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/FrBCField.lean#L47-L50

import Definitions.hex_ad.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeC
import Definitions.hex_27.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThValDescIn
import Definitions.hex_5c.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrBCField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.frBCField_of (hS : ReciprocityTheory.ChartRestriction.G.Out.SecBaseChangeAnySt) (hT : ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt)
    (hL : BcLieAnySt Xo c) : FrBCFieldSt Xo c := by sorry
