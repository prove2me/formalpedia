-- Prove2me | Theorems.hex_94.hex_0c.Thm_GlobalTheory_congChar_exists
-- name    : GlobalTheory.congChar_exists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:19:41.881045+00:00
-- url     : https://prove2.me/theorems/940cb96c-280d-4355-9de8-df1ca4beab59
-- title:
--   Global Theory: cong Char exists
-- statement:
--   The Global Theory construction uses the cong Char exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCongruenceKernelTraceCharacter.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCongruenceKernelTraceCharacter.lean#L79-L81

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCongruenceKernelTraceCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
open GlobalTheory

theorem GlobalTheory.congChar_exists : ∀ (R A : Type) [CommRing R] [IsDomain R] [AddCommGroup A] (a : ℕ) (c : R), c ≠ 0 → ∀ (φ : R →+ A), (∀ x, φ (c * x) = 0) → ∀ B : Matrix (Fin a) (Fin a) R, ∃ lam : (Matrix.GeneralLinearGroup.map (n := Fin a) (Ideal.Quotient.mk (Ideal.span {c}))).ker →* Multiplicative A, ∀ g (x : Matrix (Fin a) (Fin a) R), (g.1 : Matrix (Fin a) (Fin a) R) = 1 + c • x → lam g = Multiplicative.ofAdd (φ (B * x).trace) := by sorry
