-- Prove2me | Theorems.hex_61.hex_79.Thm_GlobalTheory_T_kummer_residue_mem_adjoin_unit
-- name    : GlobalTheory.T.kummer_residue_mem_adjoin_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:07:17.549623+00:00
-- url     : https://prove2.me/theorems/6179dc0b-7c84-5b2a-b63c-10d78706faf7
-- title:
--   T: kummer residue mem adjoin unit
-- statement:
--   The T construction uses the kummer residue mem adjoin unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerResidueMemAdjoinUnitStatement.lean#L5-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerResidueMemAdjoinUnitStatement.lean#L5-L16

import Mathlib
import Definitions.hex_56.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerResidueMemAdjoinUnit
import Mathlib
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerResidueMemAdjoinUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kummer_residue_mem_adjoin_unit : ∀ (T V : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra T V] [IsLocalHom (algebraMap T V)],
    Function.Injective (algebraMap T V) →
    ∀ (α γ : V) (ϖ : T) (m : ℕ), Irreducible ϖ → 0 < m → IsUnit γ →
    α ^ m = γ * algebraMap T V ϖ →
    (∀ h : Polynomial T, Polynomial.aeval γ h = 0 ∨
      ∃ (a : ℕ) (h' c : Polynomial T), IsUnit (Polynomial.aeval γ c) ∧ IsUnit (Polynomial.aeval γ h') ∧
        Polynomial.aeval γ c * Polynomial.aeval γ h = algebraMap T V ϖ ^ a * Polynomial.aeval γ h') →
    (∀ v : V, ∃ f g : Polynomial T, Polynomial.aeval α g ≠ 0 ∧ Polynomial.aeval α g * v = Polynomial.aeval α f) →
    ∀ v : V, IsLocalRing.residue V v ∈
      IntermediateField.adjoin (IsLocalRing.ResidueField T) {IsLocalRing.residue V γ} := by sorry
