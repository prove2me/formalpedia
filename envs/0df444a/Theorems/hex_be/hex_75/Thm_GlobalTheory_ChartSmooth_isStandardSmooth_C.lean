-- Prove2me | Theorems.hex_be.hex_75.Thm_GlobalTheory_ChartSmooth_isStandardSmooth_C
-- name    : GlobalTheory.ChartSmooth.isStandardSmooth_C
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:06:17.488135+00:00
-- url     : https://prove2.me/theorems/be7511e4-b57f-5068-a9dd-49f334bcdc77
-- title:
--   Chart Smooth: is Standard Smooth C
-- statement:
--   The Chart Smooth construction uses the is Standard Smooth C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraicChartSmooth.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraicChartSmooth.lean#L13-L31

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_12.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicChartSmooth
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.ChartSmooth

theorem GlobalTheory.ChartSmooth.isStandardSmooth_C (k : Type) [CommRing k] (D : ℕ) :
    (algebraMap k (MvPolynomial (Fin D) k)).IsStandardSmoothOfRelativeDimension D := by sorry
