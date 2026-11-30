-- Prove2me | Theorems.hex_58.hex_c3.Thm_GlobalTheory_GenericFreeness_exists_hasBasisAway_quotient
-- name    : GlobalTheory.GenericFreeness.exists_hasBasisAway_quotient
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:49:48.024027+00:00
-- url     : https://prove2.me/theorems/58c372b7-5118-4ae8-9b8a-749de4782fda
-- title:
--   Generic Freeness: exists has Basis Away quotient
-- statement:
--   The Generic Freeness construction uses the exists has Basis Away quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L445-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L445-L451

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
open GlobalTheory.GenericFreeness
universe v
variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]

theorem GlobalTheory.GenericFreeness.exists_hasBasisAway_quotient (A₀ : Type*) [CommRing A₀] [Algebra R A₀]
    [Algebra.FiniteType R A₀] (A : Type*) [CommRing A] [Algebra A₀ A] [Algebra.FiniteType A₀ A]
    {M : Type v} [AddCommGroup M] [Module R M] [Module A₀ M] [Module A M] [IsScalarTower R A₀ M]
    [IsScalarTower A₀ A M] [Module.Finite A M] (N : Submodule A₀ M) (hN : N.FG) :
    ∃ a : R, a ≠ 0 ∧ HasBasisAway a (N.restrictScalars R) ⊤ := by sorry
