-- Prove2me | Theorems.hex_9a.hex_0d.Thm_PositivityTheory_ResPlug_resK_of_resolution_of_principalisation
-- name    : PositivityTheory.ResPlug.resK_of_resolution_of_principalisation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:23.089756+00:00
-- url     : https://prove2.me/theorems/9a0db2ab-3f96-5ec4-b9d4-36683f9712e3
-- title:
--   Res Plug: res K of resolution of principalisation
-- statement:
--   The Res Plug construction uses the res K of resolution of principalisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/WeakPair.lean#L92-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/WeakPair.lean#L92-L93

import Mathlib
import Definitions.hex_7c.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ResKOfResolutionPrincipalisation
import Definitions.hex_89.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfIntegralKrullDimEqStatement
import Definitions.hex_0c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqOfIsIsoRestrictStatement
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIdealSheafAwayFromP
import Definitions.hex_d8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIntegralBlowupOfSmooth
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_9a.hex_f1.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_WeakPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.ResK ReciprocityTheory.AnForm.R
open PositivityTheory PositivityTheory.ResPlug
open GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ResKSide

theorem PositivityTheory.ResPlug.resK_of_resolution_of_principalisation (H₁ : ResolutionCharZero) (H₂ : PrincipalisationCharZero) : ResKStatement := by sorry
