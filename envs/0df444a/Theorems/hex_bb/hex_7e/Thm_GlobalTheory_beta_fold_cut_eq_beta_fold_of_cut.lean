-- Prove2me | Theorems.hex_bb.hex_7e.Thm_GlobalTheory_beta_fold_cut_eq_beta_fold_of_cut
-- name    : GlobalTheory.beta_fold_cut_eq_beta_fold_of_cut
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:16:14.969768+00:00
-- url     : https://prove2.me/theorems/bb7eee62-3cc6-5a57-9206-e413c576938c
-- title:
--   Global Theory: beta fold cut eq beta fold of cut
-- statement:
--   The Global Theory construction uses the beta fold cut eq beta fold of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelZeroPairingCutoffLocality.lean#L10-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelZeroPairingCutoffLocality.lean#L10-L49

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_67.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_PtwCut
import Definitions.hex_e1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroPairingCutoffLocality
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open GlobalTheory
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.beta_fold_cut_eq_beta_fold_of_cut : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq) (s : ℂ) (w : List (Bool × ℝ)) (χ : ℝ → ℝ) (δ ε ε₁ : ℝ) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)), C6.IsCut0 χ → (∀ x, x < δ → χ x = 0) → 0 < ε → 0 < ε₁ → ε₁ < δ * ε → B.CkOn ⊤ (B.GV P.k P.r) F → B.beta p.T.base (List.foldr (fun (a : Bool × ℝ) G => s • Q.CV P.k P.r (a.2 : ℂ) G) ((D.cutF p.T.base χ F ε₁)) w) (D.cutF p.T.base χ F ε) = B.beta p.T.base (List.foldr (fun (a : Bool × ℝ) G => s • Q.CV P.k P.r (a.2 : ℂ) G) (F) w) (D.cutF p.T.base χ F ε) := by sorry
