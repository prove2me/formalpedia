-- Prove2me | Theorems.hex_74.hex_ac.Thm_GlobalTheory_AlgRing_finite_and_isSemisimpleRing
-- name    : GlobalTheory.AlgRing.finite_and_isSemisimpleRing
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:00:11.480795+00:00
-- url     : https://prove2.me/theorems/74ac18d5-0e99-58d7-a7f3-e53342fbeaa1
-- title:
--   Alg Ring: finite and is Semisimple Ring
-- statement:
--   The Alg Ring construction uses the finite and is Semisimple Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteAndIsSemisimpleRingOfNoNilIdealsBoundedIde.lean#L338-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteAndIsSemisimpleRingOfNoNilIdealsBoundedIde.lean#L338-L375

import Mathlib
import Definitions.hex_ae.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAndIsSemisimpleRingOfNoNilIdealsBoundedIde
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AlgRing

theorem GlobalTheory.AlgRing.finite_and_isSemisimpleRing :
    ∀ (k R : Type) [Field k] [IsAlgClosed k] [Ring R] [Algebra k R] (d : ℕ),
      (∀ x : R, IsIntegral k x) → (∀ x : R, (∀ y : R, IsNilpotent (y * x)) → x = 0) →
      (∀ (m : ℕ) (e : Fin m → R), OrthogonalIdempotents e → (∀ i, e i ≠ 0) → m ≤ d) →
      Module.Finite k R ∧ IsSemisimpleRing R := by sorry
