-- Prove2me | Theorems.hex_c8.hex_a9.Thm_GroundTheory_Automorphic_Parabolic_pieceEval_apply
-- name    : GroundTheory.Automorphic.Parabolic.pieceEval_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:15:05.548159+00:00
-- url     : https://prove2.me/theorems/c8a9df1a-1bdb-5a2c-bf14-960c1af1603b
-- title:
--   Parabolic: piece Eval apply
-- statement:
--   The Parabolic construction uses the piece Eval apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthPieces.lean#L224-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthPieces.lean#L224-L229

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
open MeasureTheory Measure
variable {w : Equiv.Perm (Fin n)}

theorem GroundTheory.Automorphic.Parabolic.pieceEval_apply (σ : Representation ℂ (levi F n β) W)
    (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b))
    (f : indSpace (cellLeviSub F β δ w) (normInducing σ δ w)) :
    pieceEval w σ h f =
      (innerEquiv σ h).symm ((f : levi F n δ → innerJacquetSpace β δ w σ) 1) := by sorry
