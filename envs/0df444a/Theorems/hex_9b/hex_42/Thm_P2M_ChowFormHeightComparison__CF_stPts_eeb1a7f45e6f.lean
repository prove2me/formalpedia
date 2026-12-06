-- Prove2me | Theorems.hex_9b.hex_42.Thm_P2M_ChowFormHeightComparison__CF_stPts_eeb1a7f45e6f
-- name    : P2M_ChowFormHeightComparison__CF_stPts_eeb1a7f45e6f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:14:45.798154+00:00
-- url     : https://prove2.me/theorems/9b427005-91e6-5edf-9d91-35b8e81bf7a2
-- title:
--   P2 M Chow Form Height Comparison  CF st Pts eeb1a7f45e6f: P2 M Chow Form Height Comparison  CF st Pts eeb1a7f45e6f
-- statement:
--   The P2 M Chow Form Height Comparison  CF st Pts eeb1a7f45e6f construction uses the P2 M Chow Form Height Comparison  CF st Pts eeb1a7f45e6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean#L276-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean#L276-L277

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF

theorem P2M_ChowFormHeightComparison__CF_stPts_eeb1a7f45e6f : StPts := by sorry

alias «ChowFormHeightComparison₂».«CF».«stPts» := P2M_ChowFormHeightComparison__CF_stPts_eeb1a7f45e6f
