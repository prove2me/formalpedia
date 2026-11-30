-- Prove2me | Theorems.hex_85.hex_b2.Thm_GlobalTheory_exists_free_away_coker
-- name    : GlobalTheory.exists_free_away_coker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:33:01.976479+00:00
-- url     : https://prove2.me/theorems/85b27e61-ef62-5e33-b42a-cd3b16926868
-- title:
--   Global Theory: exists free away coker
-- statement:
--   The Global Theory construction uses the exists free away coker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L557-L561
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L557-L561

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GenericFreeness
variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {R} {A₀ : Type*} [CommRing A₀] [Algebra R A₀] [Algebra.FiniteType R A₀]
  {A : Type*} [CommRing A] [Algebra R A] [Algebra.FiniteType R A] (φ : A₀ →ₐ[R] A)

theorem GlobalTheory.exists_free_away_coker :
    ∃ a : R, a ≠ 0 ∧ Module.Free (Localization.Away a)
      (LocalizedModule.Away a (A ⧸ LinearMap.range φ.toLinearMap)) := by sorry
