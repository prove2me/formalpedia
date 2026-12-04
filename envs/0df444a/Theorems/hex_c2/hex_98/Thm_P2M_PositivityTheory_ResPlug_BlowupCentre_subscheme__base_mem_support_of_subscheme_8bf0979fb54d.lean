-- Prove2me | Theorems.hex_c2.hex_98.Thm_P2M_PositivityTheory_ResPlug_BlowupCentre_subscheme__base_mem_support_of_subscheme_8bf0979fb54d
-- name    : P2M_PositivityTheory_ResPlug_BlowupCentre_subscheme__base_mem_support_of_subscheme_8bf0979fb54d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:19:42.993596+00:00
-- url     : https://prove2.me/theorems/c2982152-8506-50dd-a760-a618f0c410f0
-- title:
--   P2 M Positivity Theory Res Plug Blowup Centre subscheme  base mem support of subscheme 8bf0979fb54d: P2 M Positivity Theory Res Plug Blowup Centre subscheme  base mem support of subscheme 8bf0979fb54d
-- statement:
--   The P2 M Positivity Theory Res Plug Blowup Centre subscheme  base mem support of subscheme 8bf0979fb54d construction uses the P2 M Positivity Theory Res Plug Blowup Centre subscheme  base mem support of subscheme 8bf0979fb54d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/ExistsFinsetComapProdIdealEqSpanProdCoord.lean#L102-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/ExistsFinsetComapProdIdealEqSpanProdCoord.lean#L102-L105

import Mathlib
import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_fe.hex_90.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsClopen
import Definitions.hex_85.hex_ae.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsChartNormalization
import Definitions.hex_05.hex_79.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NotSubsetOfDenseCompl_8b1e5979a66a1baf
import Definitions.hex_09.hex_a3.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_ExistsFinsetComapProdIdealEqSpanProdCoord
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.BlowupCentre
open FunctorialResolution FunctorialResolution.EmbeddedResolution

theorem P2M_PositivityTheory_ResPlug_BlowupCentre_subscheme__base_mem_support_of_subscheme_8bf0979fb54d {W : Scheme.{u}} (Z : W.IdealSheafData)
    (z : ↥Z.subscheme) : Z.subschemeι.base z ∈ Z.support := by sorry

alias «PositivityTheory».«ResPlug».«BlowupCentre».«subschemeι_base_mem_support_of_subscheme» := P2M_PositivityTheory_ResPlug_BlowupCentre_subscheme__base_mem_support_of_subscheme_8bf0979fb54d
