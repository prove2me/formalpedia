-- Prove2me | Theorems.hex_b1.hex_10.Thm_GlobalTheory_T_finite_and_isSemisimpleRing_of_no_nil_ideals_bounded_idempotents
-- name    : GlobalTheory.T.finite_and_isSemisimpleRing_of_no_nil_ideals_bounded_idempotents
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:33:07.317251+00:00
-- url     : https://prove2.me/theorems/b11085fc-ce22-4af2-8fa1-2571d4a379a8
-- title:
--   T: finite and is Semisimple Ring of no nil ideals bounded idempotents
-- statement:
--   The T construction uses the finite and is Semisimple Ring of no nil ideals bounded idempotents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteAndIsSemisimpleRingOfNoNilIdealsBoundedIdeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteAndIsSemisimpleRingOfNoNilIdealsBoundedIdeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ae.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAndIsSemisimpleRingOfNoNilIdealsBoundedIde
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_44.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAndIsSemisimpleRingOfNoNilIdealsBoundedIdeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.PsChar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_and_isSemisimpleRing_of_no_nil_ideals_bounded_idempotents : ∀ (k R : Type) [Field k] [IsAlgClosed k] [Ring R] [Algebra k R] (d : ℕ), (∀ x : R, IsIntegral k x) → (∀ x : R, (∀ y : R, IsNilpotent (y * x)) → x = 0) → (∀ (m : ℕ) (e : Fin m → R), OrthogonalIdempotents e → (∀ i, e i ≠ 0) → m ≤ d) → Module.Finite k R ∧ IsSemisimpleRing R := by sorry
