-- Prove2me | Theorems.hex_50.hex_39.Thm_GlobalTheory_SupMeas_exists_supMeas
-- name    : GlobalTheory.SupMeas.exists_supMeas
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:41:16.533461+00:00
-- url     : https://prove2.me/theorems/5039583e-813e-5417-b78c-537eeefae96a
-- title:
--   Sup Meas: exists sup Meas
-- statement:
--   The Sup Meas construction uses the exists sup Meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientMeasureConjugationInvariant.lean#L91-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientMeasureConjugationInvariant.lean#L91-L164

import Mathlib
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
import Definitions.hex_e6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectQuotientMeasureConjugationInvariantStatement
import Definitions.hex_24.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugationMeasurePreservingSemidirectStatement
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectMeasureRestrictionNormalPartStatement
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountableTransversalMeasureExtensionStatement
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizingElementFundamentalDomainScalingStatement
import Definitions.hex_9d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMeasureConjugationInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory GlobalTheory.SupMeas

theorem GlobalTheory.SupMeas.exists_supMeas : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (N Q : Subgroup G) [Countable Q] (m : G), IsClosed (N : Set G) → (∀ q ∈ Q, ∀ n ∈ N, q * n * q⁻¹ ∈ N) → (∀ n ∈ N, m * n * m⁻¹ ∈ N ∧ m⁻¹ * n * m ∈ N) → (∀ q ∈ Q, m⁻¹ * q * m * q⁻¹ ∈ N) → ∀ νN : Measure N, νN.IsHaarMeasure → ∀ E : Set N, IsFundamentalDomain (Q.subgroupOf N) E νN → νN E ≠ 0 → νN E ≠ ⊤ → ∀ c : ENNReal, c ≠ 0 → c ≠ ⊤ → (∀ S : Set N, c * νN (Subtype.val ⁻¹' ((fun g => m⁻¹ * g * m) '' (Subtype.val '' S))) = νN S) → Q.map (MulAut.conj m⁻¹).toMonoidHom ≤ Q ⊔ N ∧ ∃ ν : Measure ↥(Q ⊔ N), SFinite ν ∧ MeasurePreserving (fun p : ↥(Q ⊔ N) => p⁻¹) ν ν ∧ (∀ γ ∈ Q.subgroupOf (Q ⊔ N), MeasurePreserving (fun p : ↥(Q ⊔ N) => γ * p) ν ν) ∧ (∀ γ ∈ (Q.map (MulAut.conj m⁻¹).toMonoidHom).subgroupOf (Q ⊔ N), MeasurePreserving (fun p : ↥(Q ⊔ N) => γ * p) ν ν) ∧ ∃ E₁ E₂ : Set ↥(Q ⊔ N), IsFundamentalDomain (Q.subgroupOf (Q ⊔ N)) E₁ ν ∧ IsFundamentalDomain ((Q.map (MulAut.conj m⁻¹).toMonoidHom).subgroupOf (Q ⊔ N)) E₂ ν ∧ c * ν E₂ = ν E₁ ∧ ν E₁ ≠ 0 ∧ ν E₁ ≠ ⊤ := by sorry
