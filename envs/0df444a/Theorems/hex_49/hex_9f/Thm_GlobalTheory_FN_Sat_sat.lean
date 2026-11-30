-- Prove2me | Theorems.hex_49.hex_9f.Thm_GlobalTheory_FN_Sat_sat
-- name    : GlobalTheory.FN.Sat.sat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:35:48.953361+00:00
-- url     : https://prove2.me/theorems/499fdea2-f55b-4cb8-b74d-933f1b694861
-- title:
--   Sat: sat
-- statement:
--   The Sat construction uses the sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SaturationLevelFunctionsIntegralRelation.lean#L55-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SaturationLevelFunctionsIntegralRelation.lean#L55-L125

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_3f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneHolomorphicMulEqZeroIffStatement
import Definitions.hex_9e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuotientIntegralHolomorphicStatement
import Definitions.hex_cf.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularFunctionRingOverIffHasSomeLevelOverStatement
import Definitions.hex_98.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSomeLevelOverOfIntegralInvariantStatement
import Definitions.hex_f5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MdifferentiableOfHasSomeLevelOverStatement
import Definitions.hex_00.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneGermRingHomAndRestrictStatement
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SaturationLevelFunctionsIntegralRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.FN GlobalTheory.FN.Sat

theorem GlobalTheory.FN.Sat.sat : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ) (M n : ℕ) (a b : ℍ → ℂ) (p : ℕ → ℍ → ℂ), 0 < M → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) a → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) b → b ≠ 0 → (∀ γ ∈ CongruenceSubgroup.Gamma M, ∀ τ : ℍ, a (γ • τ) * b τ = a τ * b (γ • τ)) → (∀ i, InR ε.range (p i)) → p n ≠ 0 → (∀ τ, ∑ i ∈ Finset.range (n + 1), p i τ * a τ ^ i * b τ ^ (n - i) = 0) → ∃ h : ℍ → ℂ, InR ε.range h ∧ ∀ τ, p n τ * a τ = h τ * b τ := by sorry
