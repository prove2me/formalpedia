-- Prove2me | Theorems.hex_7c.hex_31.Thm_GlobalTheory_ConstLat_EigenMinor_approx_kind
-- name    : GlobalTheory.ConstLat.EigenMinor.approx_kind
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:18:58.322173+00:00
-- url     : https://prove2.me/theorems/7c319688-27b5-5629-8ab4-851d21582da7
-- title:
--   Eigen Minor: approx kind
-- statement:
--   The Eigen Minor construction uses the approx kind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalizationNearDistinctEigenvalues.lean#L95-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalizationNearDistinctEigenvalues.lean#L95-L130

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_af.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequalityStatement
import Definitions.hex_00.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalizationNearDistinctEigenvalues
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

theorem GlobalTheory.ConstLat.EigenMinor.approx_kind (hw : IsNonarchimedean w) {N g : ℕ} {ι : Type} (H : Matrix (Fin N) (Fin g) K)
    (R : Matrix (Fin N) (Fin N) K) (β : Fin g → ι) (χ : ι → K) (ε : ℝ)
    (happ : ∀ u : Fin g → K, supN w (H.mulVec u) ≤ 1 →
      supN w (R.mulVec (H.mulVec u) - H.mulVec fun l => χ (β l) * u l) ≤ ε)
    (τ : ι) (u : Fin g → K) (hu : ∀ l, β l ≠ τ → u l = 0) :
    supN w (R.mulVec (H.mulVec u) - χ τ • H.mulVec u) ≤ ε * supN w (H.mulVec u) := by sorry
