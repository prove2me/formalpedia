-- Prove2me | Theorems.hex_54.hex_56.Thm_GlobalTheory_Vert_Model_topologicalKrullDim_open_of_le_gen
-- name    : GlobalTheory.Vert.Model.topologicalKrullDim_open_of_le_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:46:28.506566+00:00
-- url     : https://prove2.me/theorems/5456daf3-06ae-5764-a813-daddb55c48f4
-- title:
--   Model: topological Krull Dim open of le gen
-- statement:
--   The Model construction uses the topological Krull Dim open of le gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopologicalKrullDimGenericOpen.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopologicalKrullDimGenericOpen.lean#L12-L31

import Mathlib
import Definitions.hex_25.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartTrdegEqRelDim
import Definitions.hex_76.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimGenericOpen
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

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
open TensorProduct
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem GlobalTheory.Vert.Model.topologicalKrullDim_open_of_le_gen : ∀ (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (M : GlobalTheory.Vert.Model O) (V : M.X.Opens), V ≤ M.gen →
    (V : Set M.X).Nonempty → topologicalKrullDim (V : Set M.X) = M.relDim := by sorry
