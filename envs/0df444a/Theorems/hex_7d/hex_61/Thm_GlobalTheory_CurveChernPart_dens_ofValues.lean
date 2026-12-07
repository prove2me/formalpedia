-- Prove2me | Theorems.hex_7d.hex_61.Thm_GlobalTheory_CurveChernPart_dens_ofValues
-- name    : GlobalTheory.CurveChernPart.dens_ofValues
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:26:00.846238+00:00
-- url     : https://prove2.me/theorems/7d61052a-aae0-586c-9c14-3999c9e0f1ea
-- title:
--   Curve Chern Part: dens of Values
-- statement:
--   The Curve Chern Part construction uses the dens of Values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveChernPartOmC1.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveChernPartOmC1.lean#L16-L26

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_6c.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConstantOneMemNonvanishing_2c1d0ce2c167870e
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLog
import Definitions.hex_74.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveChernPartOmC1
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open CategoryTheory AlgebraicGeometry MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.CurveChernPart

theorem GlobalTheory.CurveChernPart.dens_ofValues (α : ReciprocityTheory.L2DbarEstimates.V 1 → ReciprocityTheory.L2DbarEstimates.V 1 → ℂ) :
    (dens ((ofValues α : Ev 1) : Alt 1)).re = 2 * diagVal α (EuclideanSpace.single 0 1) := by sorry
