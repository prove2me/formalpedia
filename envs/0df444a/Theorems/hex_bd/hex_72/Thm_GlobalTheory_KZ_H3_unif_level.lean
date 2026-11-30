-- Prove2me | Theorems.hex_bd.hex_72.Thm_GlobalTheory_KZ_H3_unif_level
-- name    : GlobalTheory.KZ.H3.unif_level
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:01:27.178469+00:00
-- url     : https://prove2.me/theorems/bd72dcb8-8f29-43b7-87ad-1831c3f986f4
-- title:
--   H3: unif level
-- statement:
--   The H3 construction uses the unif level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UniformCongruenceLevelGamma1CapGamma0.lean#L23-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UniformCongruenceLevelGamma1CapGamma0.lean#L23-L78

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_8e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoVarPolySubstMatrixBasicLawsStatement
import Definitions.hex_ea.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniformCongruenceLevelGamma1CapGamma0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3

theorem GlobalTheory.KZ.H3.unif_level : ∀ (N l : ℕ) (R : Type) [CommRing R] (Φ : SL(2, ℤ) → MvPolynomial (Fin 2) R), 0 < N → 0 < l →
    (∃ M : ℕ, 0 < M ∧ ∀ δ ∈ CongruenceSubgroup.Gamma M, ∀ δ' ∈ CongruenceSubgroup.Gamma M, Φ (δ * δ') = Φ δ + Φ δ') →
    (∀ γ ∈ Gam N l, Near (fun δ => slP (γ : Matrix (Fin 2) (Fin 2) ℤ) (Φ (γ * δ * γ⁻¹))) Φ) →
    ∃ M : ℕ, 0 < M ∧ ∀ γ ∈ Gam N l, ∀ δ ∈ CongruenceSubgroup.Gamma M,
      slP (γ : Matrix (Fin 2) (Fin 2) ℤ) (Φ (γ * δ * γ⁻¹)) = Φ δ := by sorry
