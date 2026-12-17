-- Prove2me | Theorems.hex_c9.hex_8f.Thm_GlobalTheory_BigCell_NormalCoord_chg_blk
-- name    : GlobalTheory.BigCell.NormalCoord.chg_blk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:06:03.614175+00:00
-- url     : https://prove2.me/theorems/c98f46eb-375a-5b9c-aac1-213934ca8a8a
-- title:
--   Normal Coord: chg blk
-- statement:
--   The Normal Coord construction uses the chg blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJacobianBlockDecomposition.lean#L98-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJacobianBlockDecomposition.lean#L98-L113

import Mathlib
import Definitions.hex_37.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLApply
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJacobianBlockDecomposition
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigCell GlobalTheory.BigCell.NormalCoord
open GlobalTheory.MixDens.NormalCoord
variable {ι : Type} [Fintype ι] {r : ι → ℕ} {n D : ℕ}

theorem GlobalTheory.BigCell.NormalCoord.chg_blk (ε : Fin D ≃ Fin n ⊕ (Σ a, Low (r a))) (L : (Fin n ⊕ (Σ a, Low (r a))) → Fin D → ℂ)
    (N : Matrix (Fin n) (Fin n) ℂ) (δ : (Σ a, Low (r a)) → ℝ) (j l : Fin D) :
    chg (Matrix.of fun k j => L (ε k) j) (BigCell.blk ε N δ) j l =
      (∑ b, ∑ b', L (.inl b) j * N b b' * star (L (.inl b') l)) +
        ∑ s, (δ s : ℂ) * L (.inr s) j * star (L (.inr s) l) := by sorry
