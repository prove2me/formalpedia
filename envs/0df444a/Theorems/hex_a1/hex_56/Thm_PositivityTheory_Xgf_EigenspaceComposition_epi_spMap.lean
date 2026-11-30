-- Prove2me | Theorems.hex_a1.hex_56.Thm_PositivityTheory_Xgf_EigenspaceComposition_epi_spMap
-- name    : PositivityTheory.Xgf.EigenspaceComposition.epi_spMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:15:44.141492+00:00
-- url     : https://prove2.me/theorems/a1560af7-6b73-44da-a64c-856734dc66cc
-- title:
--   Eigenspace Composition: epi sp Map
-- statement:
--   The Eigenspace Composition construction uses the epi sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GFrameBC.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GFrameBC.lean#L13-L31

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_07.hex_7b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GBridge
import Definitions.hex_f3.hex_74.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GModel
import Definitions.hex_c4.hex_94.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_FrameBCLin
import Definitions.hex_3c.hex_81.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GFrameBC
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
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.EigenspaceComposition

theorem PositivityTheory.Xgf.EigenspaceComposition.epi_spMap {K L : Type} [Field K] [Field L] (a : K →+* L) : Epi (spMap a) := by sorry
