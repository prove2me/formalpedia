-- Prove2me | Theorems.hex_7a.hex_2a.Thm_GlobalTheory_ConstLat_EigenMinor_ge_kind
-- name    : GlobalTheory.ConstLat.EigenMinor.ge_kind
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:17:39.568743+00:00
-- url     : https://prove2.me/theorems/7a2a5230-04e1-5b7d-9b89-24277abb0f94
-- title:
--   Eigen Minor: ge kind
-- statement:
--   The Eigen Minor construction uses the ge kind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalizationNearDistinctEigenvalues.lean#L261-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalizationNearDistinctEigenvalues.lean#L261-L318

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
variable {K : Type} [Field K] {w : AbsoluteValue K ℝ}
variable (hw : IsNonarchimedean w) {N g : ℕ} {ι : Type} (H : Matrix (Fin N) (Fin g) K)
    (P Q R : Matrix (Fin N) (Fin N) K) (b : Fin N → ι) (β : Fin g → ι) (χ : ι → K) (lam : ι → ℝ) (η ε : ℝ)
    (hη : 0 < η) (hε : ε < η ^ 3) (hPQ : P * Q = 1) (hb : ∀ i j, w (P i j) ≤ η⁻¹ ∧ w (Q i j) ≤ η⁻¹)
    (hD : P * R * Q = Matrix.diagonal (fun r => χ (b r))) (hsep : ∀ σ τ, σ ≠ τ → η ≤ w (χ σ - χ τ))
    (hlam : ∀ (τ : ι) (y : Fin N → K), (∀ r, b r ≠ τ → y r = 0) → supN w y = lam τ * supN w (Q.mulVec y))
    (happ : ∀ u : Fin g → K, supN w (H.mulVec u) ≤ 1 →
      supN w (R.mulVec (H.mulVec u) - H.mulVec fun l => χ (β l) * u l) ≤ ε)
include hw hη hε hPQ hb hD hsep hlam happ

theorem GlobalTheory.ConstLat.EigenMinor.ge_kind (u : Fin g → K) (τ : ι) :
    lam τ * supN w (H.mulVec (fun l => if β l = τ then u l else 0)) ≤ supN w ((P * H).mulVec u) := by sorry
