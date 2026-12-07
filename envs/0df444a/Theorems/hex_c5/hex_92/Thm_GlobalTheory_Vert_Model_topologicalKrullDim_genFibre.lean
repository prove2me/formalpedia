-- Prove2me | Theorems.hex_c5.hex_92.Thm_GlobalTheory_Vert_Model_topologicalKrullDim_genFibre
-- name    : GlobalTheory.Vert.Model.topologicalKrullDim_genFibre
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:45:06.844958+00:00
-- url     : https://prove2.me/theorems/c592d752-a9da-5483-8350-0f270ca3dbb4
-- title:
--   Model: topological Krull Dim gen Fibre
-- statement:
--   The Model construction uses the topological Krull Dim gen Fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartTrdegEqRelDim.lean#L62-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartTrdegEqRelDim.lean#L62-L118

import Mathlib
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_8d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimGen
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_25.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartTrdegEqRelDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.VB
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model
open TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem GlobalTheory.Vert.Model.topologicalKrullDim_genFibre : ∀ (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (Z Z₁ : Model O) (f : Hom Z₁ Z),
    topologicalKrullDim f.genFibre = f.relDim := by sorry
