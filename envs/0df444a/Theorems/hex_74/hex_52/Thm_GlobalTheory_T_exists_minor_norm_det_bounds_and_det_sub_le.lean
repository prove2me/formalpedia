-- Prove2me | Theorems.hex_74.hex_52.Thm_GlobalTheory_T_exists_minor_norm_det_bounds_and_det_sub_le
-- name    : GlobalTheory.T.exists_minor_norm_det_bounds_and_det_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:43:25.571489+00:00
-- url     : https://prove2.me/theorems/7452891c-deb8-54cd-b62b-bfb04810b62f
-- title:
--   T: exists minor norm det bounds and det sub le
-- statement:
--   The T construction uses the exists minor norm det bounds and det sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitMinorApproximationStatement.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitMinorApproximationStatement.lean#L17-L23

import Mathlib
import Definitions.hex_06.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMinorApproximation
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_64.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMinorApproximationStatement
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_minor_norm_det_bounds_and_det_sub_le : ∀ (p : ℕ) [Fact p.Prime] (n m g : ℕ) (d : ℂ_[p]) (A Cc : Fin g → Fin m → ℂ_[p]) (G : Matrix (Fin m) (Fin m) ℂ_[p])
    (M : Fin m → Fin g → ℂ_[p]), d ≠ 0 → (∀ k j, ‖Cc k j‖ ≤ 1) → (∀ k j, ‖Cc k j - A k j‖ ≤ (p : ℝ)⁻¹ ^ n) →
    (∀ i k, ‖M i k‖ ≤ 1) → ‖G.det‖ = 1 → (∀ i j, d * G i j = ∑ k, M i k * A k j) →
    ∃ K : Fin m → Fin g, ‖d‖ ^ m ≤ ‖(Matrix.of fun k j => A (K k) j).det‖ ∧
      ‖(Matrix.of fun k j => A (K k) j).det‖ ≤ 1 ∧
      ‖(Matrix.of fun k j => Cc (K k) j).det - (Matrix.of fun k j => A (K k) j).det‖ ≤ (p : ℝ)⁻¹ ^ n := by sorry
