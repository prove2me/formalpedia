-- Prove2me | Theorems.hex_7c.hex_8d.Thm_GlobalTheory_ConstLat_EigenMinor_graded_minor_log_eigen
-- name    : GlobalTheory.ConstLat.EigenMinor.graded_minor_log_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:15:59.564836+00:00
-- url     : https://prove2.me/theorems/7c8d41ea-a353-5847-9da0-9459514efda2
-- title:
--   Eigen Minor: graded minor log eigen
-- statement:
--   The Eigen Minor construction uses the graded minor log eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalizationNearDistinctEigenvalues.lean#L326-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalizationNearDistinctEigenvalues.lean#L326-L429

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_af.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequalityStatement
import Definitions.hex_00.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalizationNearDistinctEigenvalues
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.EigenMinor

theorem GlobalTheory.ConstLat.EigenMinor.graded_minor_log_eigen : ∀ {K : Type} [Field K] (w : AbsoluteValue K ℝ), IsNonarchimedean w → ∀ {N g : ℕ} {ι : Type}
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
