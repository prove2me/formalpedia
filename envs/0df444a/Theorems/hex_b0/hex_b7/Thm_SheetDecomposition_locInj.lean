-- Prove2me | Theorems.hex_b0.hex_b7.Thm_SheetDecomposition_locInj
-- name    : SheetDecomposition.locInj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T17:31:16.07779+00:00
-- url     : https://prove2.me/theorems/b0b7abc0-5018-5167-9664-95878150a3c9
-- title:
--   Sheet Decomposition: loc Inj
-- statement:
--   The Sheet Decomposition construction uses the loc Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/LocInj.lean#L45-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/LocInj.lean#L45-L71

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_53.hex_50.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInjA
import Definitions.hex_85.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallAutomorphismInverseExists
import Definitions.hex_dc.hex_47.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp

theorem SheetDecomposition.locInj : LocInj := by sorry
