-- Prove2me | Theorems.hex_85.hex_df.Thm_GlobalTheory_exists_free_away_quotient
-- name    : GlobalTheory.exists_free_away_quotient
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:14:52.288121+00:00
-- url     : https://prove2.me/theorems/85dfd206-16da-533b-85e1-004a72320de9
-- title:
--   Global Theory: exists free away quotient
-- statement:
--   The Global Theory construction uses the exists free away quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L545-L552
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L545-L552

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

theorem GlobalTheory.exists_free_away_quotient (A₀ : Type*) [CommRing A₀] [Algebra R A₀]
    [Algebra.FiniteType R A₀] (A : Type*) [CommRing A] [Algebra A₀ A] [Algebra.FiniteType A₀ A]
    {M : Type*} [AddCommGroup M] [Module R M] [Module A₀ M] [Module A M] [IsScalarTower R A₀ M]
    [IsScalarTower A₀ A M] [Module.Finite A M] (N : Submodule A₀ M) (hN : N.FG) :
    ∃ a : R, a ≠ 0 ∧ ∀ b, a ∣ b →
      Module.Free (Localization.Away b) (LocalizedModule.Away b (M ⧸ N.restrictScalars R)) := by sorry
