-- Prove2me | Theorems.hex_b7.hex_bb.Thm_GlobalTheory_reduced_fibres_almost_all
-- name    : GlobalTheory.reduced_fibres_almost_all
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:38.435926+00:00
-- url     : https://prove2.me/theorems/b7bb8f12-f5e7-40c3-835c-fce1b4df20d3
-- title:
--   Global Theory: reduced fibres almost all
-- statement:
--   The Global Theory construction uses the reduced fibres almost all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducedFibresAlmostAll.lean#L8-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducedFibresAlmostAll.lean#L8-L40

import Mathlib
import Definitions.hex_ee.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducedFibresAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
attribute [local instance] FractionRing.liftAlgebra
open GlobalTheory

theorem GlobalTheory.reduced_fibres_almost_all (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A]
    [IsDedekindDomain A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
    [Module.Finite k[X] A] [Module.Free k[X] A] :
    ∃ δ : k[X], δ ≠ 0 ∧ ∀ α : k, δ.eval α ≠ 0 → ∀ Q : Ideal A, Q.IsMaximal →
      algebraMap k[X] A (X - C α) ∉ Q ^ 2 := by sorry
