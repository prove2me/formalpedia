-- Prove2me | Theorems.hex_b5.hex_5e.Thm_GlobalTheory_T_log_colMinor_mul_Iic_sub_Iio_eq_block_add_log
-- name    : GlobalTheory.T.log_colMinor_mul_Iic_sub_Iio_eq_block_add_log
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:21:59.304944+00:00
-- url     : https://prove2.me/theorems/b55e52c7-a4ba-563d-850b-b2f09a15fa3b
-- title:
--   T: log col Minor mul Iic sub Iio eq block add log
-- statement:
--   The T construction uses the log col Minor mul Iic sub Iio eq block add log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalizationNearDistinctEigenvaluesStatement.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalizationNearDistinctEigenvaluesStatement.lean#L9-L20

import Mathlib
import Definitions.hex_00.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalizationNearDistinctEigenvalues
import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_85.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalizationNearDistinctEigenvaluesStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_colMinor_mul_Iic_sub_Iio_eq_block_add_log : ∀ {K : Type} [Field K] (w : AbsoluteValue K ℝ), IsNonarchimedean w → ∀ {N g : ℕ} {ι : Type}
    (H : Matrix (Fin N) (Fin g) K) (P Q R : Matrix (Fin N) (Fin N) K) (b : Fin N → ι) (β : Fin g → ι) (χ : ι → K)
    (lam : ι → ℝ) (η ε : ℝ), 0 < η → η ≤ 1 → ε < η ^ 3 → P * Q = 1 → (∀ i j, w (P i j) ≤ η⁻¹ ∧ w (Q i j) ≤ η⁻¹) →
    P * R * Q = Matrix.diagonal (fun r => χ (b r)) → (∀ σ τ, σ ≠ τ → η ≤ w (χ σ - χ τ)) →
    (∀ (τ : ι) (y : Fin N → K), (∀ r, b r ≠ τ → y r = 0) → supN w y = lam τ * supN w (Q.mulVec y)) →
    (∀ u : Fin g → K, supN w (H.mulVec u) ≤ 1 →
      supN w (R.mulVec (H.mulVec u) - H.mulVec fun l => χ (β l) * u l) ≤ ε) →
    0 < colMinor w H Finset.univ →
    0 < colMinor w (P * H) Finset.univ ∧ ∀ i : Fin g, 0 < lam (β i) ∧
      Real.log (colMinor w (P * H) (Finset.Iic i)) - Real.log (colMinor w (P * H) (Finset.Iio i)) =
        Real.log (colMinor w H (blkLe β i)) - Real.log (colMinor w H (blkLt β i)) + Real.log (lam (β i)) := by sorry
