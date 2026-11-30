-- Prove2me | Theorems.hex_ce.hex_b6.Thm_PositivityTheory_UnitarySelfGeneration_tw_ok
-- name    : PositivityTheory.UnitarySelfGeneration.tw_ok
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:56:13.326344+00:00
-- url     : https://prove2.me/theorems/ceb6d112-5e8c-5588-b1ae-c4cf39cffcf7
-- title:
--   Unitary Self Generation: tw ok
-- statement:
--   The Unitary Self Generation construction uses the tw ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwOk.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwOk.lean#L12-L22

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_67.hex_19.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwMb
import Definitions.hex_ff.hex_17.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwSub
import Definitions.hex_11.hex_42.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwTate
import Definitions.hex_c2.hex_8b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwDet
import Definitions.hex_c1.hex_91.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwOk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.UnitarySelfGeneration

theorem PositivityTheory.UnitarySelfGeneration.tw_ok : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (B : Type) [CommRing B] (b : Base l B) (S : Scheme.{0}) (s : S ⟶ Sp B) (o : Obj D l b s) (g : HostAut H) (a : TwIso D g), TwOK o g a := by sorry
