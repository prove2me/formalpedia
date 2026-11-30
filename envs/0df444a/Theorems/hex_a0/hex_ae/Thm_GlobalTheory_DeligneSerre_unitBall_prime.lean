-- Prove2me | Theorems.hex_a0.hex_ae.Thm_GlobalTheory_DeligneSerre_unitBall_prime
-- name    : GlobalTheory.DeligneSerre.unitBall_prime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T02:50:55.880508+00:00
-- url     : https://prove2.me/theorems/a0aef8c2-6048-5519-962f-1037b7246930
-- title:
--   Deligne Serre: unit Ball prime
-- statement:
--   The Deligne Serre construction uses the unit Ball prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralHeckeEigensystemDeligneSerre.lean#L84-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralHeckeEigensystemDeligneSerre.lean#L84-L108

import Mathlib
import Definitions.hex_80.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExistsCommonEigenvectorMemStatement
import Definitions.hex_62.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteJointEigensystemsStatement
import Definitions.hex_82.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatricesIntertwiningOfSemilinearStatement
import Definitions.hex_ff.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEigenvalueLeOneOfEntries
import Definitions.hex_aa.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralHeckeEigensystemDeligneSerre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.DeligneSerre

theorem GlobalTheory.DeligneSerre.unitBall_prime (R : Type) [CommRing R] (l : ℕ) [Fact l.Prime] (χ : R →+* PadicAlgCl l)
    (h : ∀ p, ‖χ p‖ ≤ 1) : ∃ P : Ideal R, P.IsPrime ∧ ∀ p, p ∈ P ↔ ‖χ p‖ < 1 := by sorry
