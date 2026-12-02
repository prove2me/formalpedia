-- Prove2me | Theorems.hex_5d.hex_21.Thm_SheetDecomposition_InLevel_congr
-- name    : SheetDecomposition.InLevel.congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T17:31:07.297166+00:00
-- url     : https://prove2.me/theorems/5d216000-73f1-5600-814d-94c89c19e0af
-- title:
--   In Level: congr
-- statement:
--   The In Level construction uses the congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/LocInj.lean#L11-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/LocInj.lean#L11-L43

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_53.hex_50.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInjA
import Definitions.hex_85.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallAutomorphismInverseExists
import Definitions.hex_dc.hex_47.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInj
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr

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

theorem SheetDecomposition.InLevel.congr {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Tor.Level H} {D : Datum H}
    {γ : D.La ≃ₗ[𝓞 E] D.La} (h : InLevel l D γ) (v : D.La) : ∃ e, γ v = v + l.M • e := by sorry
