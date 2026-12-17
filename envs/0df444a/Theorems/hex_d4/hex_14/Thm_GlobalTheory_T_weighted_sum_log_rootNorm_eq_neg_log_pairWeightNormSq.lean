-- Prove2me | Theorems.hex_d4.hex_14.Thm_GlobalTheory_T_weighted_sum_log_rootNorm_eq_neg_log_pairWeightNormSq
-- name    : GlobalTheory.T.weighted_sum_log_rootNorm_eq_neg_log_pairWeightNormSq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:36:01.115507+00:00
-- url     : https://prove2.me/theorems/d414853f-fe13-567d-a14b-b8ac052471b9
-- title:
--   T: weighted sum log root Norm eq neg log pair Weight Norm Sq
-- statement:
--   The T construction uses the weighted sum log root Norm eq neg log pair Weight Norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockGramDeterminantBoundsStatement.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockGramDeterminantBoundsStatement.lean#L11-L22

import Mathlib
import Definitions.hex_62.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGramDeterminantBounds
import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_38.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGramDeterminantBoundsStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weighted_sum_log_rootNorm_eq_neg_log_pairWeightNormSq : ∀ {T : Type} [Fintype T] {ι : Type} [Fintype ι] {N j : ℕ} (hpq : j + (N - j) = N)
    (Zm : T → (ι → ℂ) → Matrix (Fin j) (Fin (N - j)) ℂ) (GW : T → (ι → ℂ) → Matrix (Fin j) (Fin j) ℂ)
    (GΩ : T → (ι → ℂ) → Matrix (Fin (N - j)) (Fin (N - j)) ℂ) (cW cΩ : T → ℝ) (v : ι → ℂ),
    (∀ τ, 0 < cW τ) → (∀ τ, 0 < cΩ τ) → (∀ τ, (1 - (Zm τ v)ᴴ * Zm τ v).PosDef) → (∀ τ, IsUnit (GW τ v).det) →
    (∀ τ, IsUnit (GΩ τ v).det) → ∀ u : T → Fin N → ℝ,
    ∑ x : T × Fin N, u x.1 x.2 * (Real.log (rootNorm N j (cW x.1) (cΩ x.1) (GW x.1 v) (GΩ x.1 v) (Zm x.1 v) x.2) / 2) =
      -Real.log (GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.pairWeightNormSq (p := fun _ => j) (q := fun _ => N - j)
          (fun τ x => (cW τ : ℂ) • GlobalTheory.HermFrame.quotGram (modelHodgeGram (Zm τ x)))
          (fun τ x => (((cΩ τ)⁻¹ : ℝ) : ℂ) • -GlobalTheory.HermFrame.subGram (modelHodgeGram (Zm τ x))) id
          (fun τ x => (GW τ x)ᵀ) (fun τ x => ((GΩ τ x).submatrix Fin.rev id)⁻¹)
          (fun τ k => u τ (Fin.cast hpq k)) v) / 2 := by sorry
