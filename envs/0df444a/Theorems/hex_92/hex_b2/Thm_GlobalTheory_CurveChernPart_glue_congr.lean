-- Prove2me | Theorems.hex_92.hex_b2.Thm_GlobalTheory_CurveChernPart_glue_congr
-- name    : GlobalTheory.CurveChernPart.glue_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:26:01.126646+00:00
-- url     : https://prove2.me/theorems/92b2b32d-8ef0-51b2-9f98-20bae3096e03
-- title:
--   Curve Chern Part: glue congr
-- statement:
--   The Curve Chern Part construction uses the glue congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveChernPartOmC1.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveChernPartOmC1.lean#L28-L34

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_6c.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConstantOneMemNonvanishing_2c1d0ce2c167870e
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLog
import Definitions.hex_74.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveChernPartOmC1
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source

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

theorem GlobalTheory.CurveChernPart.glue_congr {M ι : Type} [TopologicalSpace M] [MeasurableSpace M] {n : ℕ}
    (e : ι → OpenPartialHomeomorph M (ReciprocityTheory.L2DbarEstimates.V n)) {ρ ρ' : ι → M → ENNReal}
    (H : ∀ i, ∀ y ∈ (e i).source, ρ i y = ρ' i y) :
    ChartGlue.glueMeas e ρ = ChartGlue.glueMeas e ρ' := by sorry
