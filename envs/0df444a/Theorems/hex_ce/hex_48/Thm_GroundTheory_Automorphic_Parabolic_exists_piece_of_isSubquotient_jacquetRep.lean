-- Prove2me | Theorems.hex_ce.hex_48.Thm_GroundTheory_Automorphic_Parabolic_exists_piece_of_isSubquotient_jacquetRep
-- name    : GroundTheory.Automorphic.Parabolic.exists_piece_of_isSubquotient_jacquetRep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:47:56.442647+00:00
-- url     : https://prove2.me/theorems/ce48112e-e934-5d58-9b18-3143fb25332c
-- title:
--   Parabolic: exists piece of is Subquotient jacquet Rep
-- statement:
--   The Parabolic construction uses the exists piece of is Subquotient jacquet Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthCuspidal.lean#L19-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthCuspidal.lean#L19-L38

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
import Definitions.hex_82.hex_53.Def_GroundTheory_AutomorphicForms_FiniteLengthCuspidal
import Theorems.hex_82.hex_49.Thm_GroundTheory_Automorphic_IsSubquotient_jacquetRep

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
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W}

theorem GroundTheory.Automorphic.Parabolic.exists_piece_of_isSubquotient_jacquetRep [σ.IsIrreducible] (hσ : IsSmooth σ)
    (hc : IsCuspidal σ) {δ : Fin n → ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U]
    {τ : Representation ℂ (levi F n δ) U} [τ.IsIrreducible] (hτ : IsSmooth τ)
    (hτc : IsCuspidal τ) (h : IsSubquotient τ (jacquetRep F n δ (parabolicInd F n β σ))) :
    ∃ w : Equiv.Perm (Fin n), ∃ _ : ∀ a b, δ a = δ b ↔ β (w a) = β (w b),
      IsSubquotient τ (indRep (cellLeviSub F β δ w) (normInducing σ δ w)) := by sorry
