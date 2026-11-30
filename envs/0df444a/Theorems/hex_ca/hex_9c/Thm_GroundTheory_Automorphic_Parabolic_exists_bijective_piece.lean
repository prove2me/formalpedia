-- Prove2me | Theorems.hex_ca.hex_9c.Thm_GroundTheory_Automorphic_Parabolic_exists_bijective_piece
-- name    : GroundTheory.Automorphic.Parabolic.exists_bijective_piece
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:15:26.271128+00:00
-- url     : https://prove2.me/theorems/ca9cc0e5-2908-537e-b336-e1a53a4e5fc2
-- title:
--   Parabolic: exists bijective piece
-- statement:
--   The Parabolic construction uses the exists bijective piece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthPieces.lean#L231-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthPieces.lean#L231-L256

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

theorem GroundTheory.Automorphic.Parabolic.exists_bijective_piece {σ : Representation ℂ (levi F n β) W} (hσ : IsSmooth σ)
    (w : Equiv.Perm (Fin n)) (h : ∀ a b, δ a = δ b ↔ β (w a) = β (w b)) :
    ∃ e : Representation.IntertwiningMap (indRep (cellLeviSub F β δ w) (normInducing σ δ w))
      (σ.comp (leviConj w h).toMulEquiv.toMonoidHom), Function.Bijective e := by sorry
