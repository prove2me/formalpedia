-- Prove2me | Theorems.hex_4b.hex_9b.Thm_GlobalTheory_K5_Orth_normalize
-- name    : GlobalTheory.K5.Orth.normalize
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:05:04.842204+00:00
-- url     : https://prove2.me/theorems/4b9b706d-ed85-5bf9-b879-781653f8ce63
-- title:
--   Orth: normalize
-- statement:
--   The Orth construction uses the normalize property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerParameterPowersOrthogonalGeometricInvariant.lean#L66-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerParameterPowersOrthogonalGeometricInvariant.lean#L66-L151

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_05.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowDivPrimeZpowIntegralClosureUnitStatement
import Definitions.hex_eb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricFixedMemClosureFiniteAlgZpStatement
import Definitions.hex_d6.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerParameterNotPowModMaximalIdealAdjoinAlgebraStatement
import Definitions.hex_44.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueTowerPowersLinearIndependentStatement
import Definitions.hex_5e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerParameterPowersOrthogonalGeometricInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Orth
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.K5.Orth.normalize (h : IsClo p Ω)
    (hV : ∀ x : Ω, x ≠ 0 → ∃ (a : ℤ) (b : ℕ), 0 < b ∧ IsInt p (x ^ b / (p : Ω) ^ a) ∧
      IsInt p ((p : Ω) ^ a / x ^ b))
    (n : ℕ) (c : ℕ → Ω) (hc : ∃ j < n, ¬ IsInt p (c j)) :
    ∃ l : Ω, IsAlgZp p l ∧ (∃ m : ℕ, 0 < m ∧ IsInt p (l ^ m / (p : Ω))) ∧
      (∀ j < n, IsInt p (l * c j)) ∧
      ∃ j < n, ¬ ∃ m : ℕ, 0 < m ∧ IsInt p ((l * c j) ^ m / (p : Ω)) := by sorry
