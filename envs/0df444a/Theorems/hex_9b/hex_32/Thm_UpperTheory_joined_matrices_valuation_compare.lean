-- Prove2me | Theorems.hex_9b.hex_32.Thm_UpperTheory_joined_matrices_valuation_compare
-- name    : UpperTheory.joined_matrices_valuation_compare
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:25:45.054603+00:00
-- url     : https://prove2.me/theorems/9b32d792-70b7-53de-bd40-53fef561f9c9
-- title:
--   Upper Theory: joined matrices valuation compare
-- statement:
--   The Upper Theory construction uses the joined matrices valuation compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/JoinedMatricesValuationCompare.lean#L152-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/JoinedMatricesValuationCompare.lean#L152-L246

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_70.hex_0a.Def_Development_AutomorphicArithmetic_DivisorFrames_JoinedMatricesValuationCompare
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame
open UpperTheory.JoinedMatrixIntegral

theorem UpperTheory.joined_matrices_valuation_compare :
    ∀ (K : Type) [Field K] (w : AbsoluteValue K ℝ), IsNonarchimedean w → ∀ (r s N : ℕ) (h : r + s = N) (M₁ M₁' : Matrix (Fin N) (Fin r) K) (M₂ L M₂' L' : Matrix (Fin N) (Fin s) K) (σ₁ : Fin r → Fin N) (σ₂ : Fin s → Fin N) (t : Matrix (Fin r) (Fin r) K) (t' : Matrix (Fin s) (Fin s) K), (∀ k i, w (M₁ k i) ≤ 1) → (∀ k i, w (M₂ k i) ≤ 1) → (∀ k i, w (L k i) ≤ 1) → (∀ k i, w (M₁' k i) ≤ 1) → (∀ k i, w (M₂' k i) ≤ 1) → (∀ k i, w (L' k i) ≤ 1) → (M₁.submatrix σ₁ id).det = 1 → (M₂.submatrix σ₂ id).det = 1 → M₂ᵀ * L = 1 → M₂'ᵀ * L' = 1 → (∀ i j, w ((M₁ᵀ * M₂) i j) < 1) → w (joinM h M₁ L).det = 1 → w (joinM h M₁' L').det = 1 → t.BlockTriangular id → t'.BlockTriangular id → (∀ j, w (t' j j) = 1) → (∀ k i, w (M₁' k i - (M₁ * t) k i) < 1) → (∀ k i, w (M₂' k i - (M₂ * t') k i) < 1) → ∃ B : Matrix (Fin N) (Fin N) K, B.BlockTriangular id ∧ (∀ i k, w ((joinM h M₁ L * B) i k) ≤ 1) ∧ w (joinM h M₁ L * B).det = 1 ∧ (∀ i k, w (joinM h M₁' L' i k - (joinM h M₁ L * B) i k) < 1) ∧ (∀ i, w (B (lo h i) (lo h i) - t i i) < 1) ∧ ∀ j, w (B (hi h j) (hi h j) * t' j j - 1) < 1 := by sorry
