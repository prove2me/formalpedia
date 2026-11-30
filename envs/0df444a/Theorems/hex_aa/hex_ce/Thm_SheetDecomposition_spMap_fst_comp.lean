-- Prove2me | Theorems.hex_aa.hex_ce.Thm_SheetDecomposition_spMap_fst_comp
-- name    : SheetDecomposition.spMap_fst_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:19:29.851929+00:00
-- url     : https://prove2.me/theorems/aace5357-be02-5a04-a7e9-ba115cabf911
-- title:
--   Sheet Decomposition: sp Map fst comp
-- statement:
--   The Sheet Decomposition construction uses the sp Map fst comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifCoord.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifCoord.lean#L13-L14

import Definitions.hex_b4.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifDefsB
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_8e.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifCoord
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open AlgebraicGeometry CategoryTheory Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.TangentOrigin

theorem SheetDecomposition.spMap_fst_comp {R : Type} [CommRing R] (φ : R →+* DualNumber ℂ) :
    spMap fstC ≫ spMap φ = spMap (fstC.comp φ) := by sorry
