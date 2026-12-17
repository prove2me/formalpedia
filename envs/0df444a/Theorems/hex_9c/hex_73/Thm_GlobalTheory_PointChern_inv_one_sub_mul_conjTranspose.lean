-- Prove2me | Theorems.hex_9c.hex_73.Thm_GlobalTheory_PointChern_inv_one_sub_mul_conjTranspose
-- name    : GlobalTheory.PointChern.inv_one_sub_mul_conjTranspose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:03:28.522477+00:00
-- url     : https://prove2.me/theorems/9c738252-8b92-566a-b5d3-d18d9dbb920e
-- title:
--   Point Chern: inv one sub mul conj Transpose
-- statement:
--   The Point Chern construction uses the inv one sub mul conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernCurvatureModelGramConjugateEmbedding.lean#L64-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernCurvatureModelGramConjugateEmbedding.lean#L64-L78

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_29.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernCurvatureModelGramConjugateEmbedding
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.PointChern
open GlobalTheory.HermFrame Matrix
variable {n p q : ℕ} (Z : ReciprocityTheory.L2DbarEstimates.V n →ₗ[ℂ] Matrix (Fin p) (Fin q) ℂ)

theorem GlobalTheory.PointChern.inv_one_sub_mul_conjTranspose (z : Matrix (Fin p) (Fin q) ℂ) (hu : IsUnit (1 - zᴴ * z).det) :
    (1 - z * zᴴ)⁻¹ = 1 + z * (1 - zᴴ * z)⁻¹ * zᴴ := by sorry
