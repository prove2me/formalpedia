-- Prove2me | Theorems.hex_5c.hex_5e.Thm_RootFieldNumerics_RF_rootFlatOnHodge_of
-- name    : RootFieldNumerics.RF.rootFlatOnHodge_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:15:55.598071+00:00
-- url     : https://prove2.me/theorems/5c5eeaa2-9c40-50d0-a71a-ebde0ea0ada4
-- title:
--   RF: root Flat On Hodge of
-- statement:
--   The RF construction uses the root Flat On Hodge of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RootFlatOnHodgeOf.lean#L30-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RootFlatOnHodgeOf.lean#L30-L73

import Definitions.hex_a3.hex_4d.Def_Development_WeilBound_CoreStatements_FlagImmersions_TauInInjective
import Definitions.hex_e7.hex_08.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsPoint
import Definitions.hex_0d.hex_13.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NearRecordOfValue
import Definitions.hex_ed.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSystemSplitFibresStatement
import Definitions.hex_ac.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatHermRootLineDegreeStatement
import Definitions.hex_6b.hex_79.Def_Development_WeilBound_CoreStatements_FlagImmersions_RootFlatOnHodgeOf
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open RootFieldNumerics RootFieldNumerics.RF

theorem RootFieldNumerics.RF.rootFlatOnHodge_of (h1 : CptEx) (h2 : PeriodOf) (h3 : SmoothLine) (h4 : LocalCmp) (h5 : ChiEx) (h6 : Numerics)
    (hFD : FlatDegree) (hG : Top.Given) : RootFlatOnHodge := by sorry
