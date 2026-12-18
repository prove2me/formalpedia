-- Prove2me | Theorems.hex_ab.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_CmpTiedK_cmpHodgeTied
-- name    : GlobalTheory.CompanionTheory.Ar.CmpTiedK.cmpHodgeTied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:22:29.454476+00:00
-- url     : https://prove2.me/theorems/ab076936-26eb-505c-ada6-a70e164e8c8d
-- title:
--   Cmp Tied K: cmp Hodge Tied
-- statement:
--   The Cmp Tied K construction uses the cmp Hodge Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/CmpHodgeTied.lean#L16-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/CmpHodgeTied.lean#L16-L48

import Mathlib
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_a7.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistAutomorphism
import Definitions.hex_0a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelTwistedComparisonStatement
import Definitions.hex_14.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistFrameCompatStatement
import Definitions.hex_b4.hex_cc.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwistedGramMatricesMatch
import Definitions.hex_53.hex_fd.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwistedBundlesMatchModels
import Definitions.hex_80.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeIsoCompatStatement
import Definitions.hex_f1.hex_33.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CmpHodgeTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CmpTiedK
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.CmpTiedK.cmpHodgeTied : HodgeComparisonCompatibility := by sorry
