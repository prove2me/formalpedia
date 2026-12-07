-- Prove2me | Theorems.hex_9c.hex_57.Thm_GlobalTheory_NormalGenSmooth_isRegularLocalRing_of_isIntegrallyClosed
-- name    : GlobalTheory.NormalGenSmooth.isRegularLocalRing_of_isIntegrallyClosed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:45:13.540621+00:00
-- url     : https://prove2.me/theorems/9c57fd38-8cf1-5454-854a-90aa3ea2e30c
-- title:
--   Normal Gen Smooth: is Regular Local Ring of is Integrally Closed
-- statement:
--   The Normal Gen Smooth construction uses the is Regular Local Ring of is Integrally Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalCurveSmoothNearPoint.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalCurveSmoothNearPoint.lean#L17-L27

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_9a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqSucc
import Definitions.hex_ad.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalCurveSmoothNearPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open scoped TensorProduct
open GlobalTheory GlobalTheory.NormalGenSmooth
open GlobalTheory.RegGenSmooth

theorem GlobalTheory.NormalGenSmooth.isRegularLocalRing_of_isIntegrallyClosed (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (hd : ringKrullDim R ≤ 1) :
    IsRegularLocalRing R := by sorry
