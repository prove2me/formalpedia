-- Prove2me | Theorems.hex_a5.hex_2b.Thm_GlobalTheory_SupMeas_haar_invariances
-- name    : GlobalTheory.SupMeas.haar_invariances
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:41:14.477621+00:00
-- url     : https://prove2.me/theorems/a52b3020-353f-523e-9454-ee9f3336fb76
-- title:
--   Sup Meas: haar invariances
-- statement:
--   The Sup Meas construction uses the haar invariances property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientMeasureConjugationInvariant.lean#L29-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientMeasureConjugationInvariant.lean#L29-L85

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

theorem GlobalTheory.SupMeas.haar_invariances {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (Γ : Subgroup K) [Countable Γ] (μ : Measure K) [μ.IsHaarMeasure] (E : Set K) (hE : IsFundamentalDomain Γ E μ)
    (h0 : μ E ≠ 0) (h1 : μ E ≠ ⊤) :
    (∀ g : K, MeasurePreserving (· * g) μ μ) ∧ MeasurePreserving (fun x : K => x⁻¹) μ μ ∧
    ∀ φ : K ≃* K, Continuous φ → Continuous φ.symm → (∀ γ ∈ Γ, φ γ ∈ Γ) → (∀ γ ∈ Γ, φ.symm γ ∈ Γ) →
      MeasurePreserving φ μ μ := by sorry
