-- Prove2me | Theorems.hex_56.hex_a0.Thm_GlobalTheory_T_strictFundamentalDomain_measure_eq
-- name    : GlobalTheory.T.strictFundamentalDomain_measure_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:50:35.21518+00:00
-- url     : https://prove2.me/theorems/56a06f7e-6d84-5be6-bd58-f1b0c507474e
-- title:
--   T: strict Fundamental Domain measure eq
-- statement:
--   The T construction uses the strict Fundamental Domain measure eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrictFundamentalDomainMeasureEqStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StrictFundamentalDomainMeasureEqStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalDomainMeasureEq
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_1c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalDomainMeasureEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.strictFundamentalDomain_measure_eq : ∀ {G X : Type} [Group G] [Countable G] [MeasurableSpace X] (μ : Measure X) (ρ : G → X → X) (NN D D' : Set X), MeasurableSet NN → μ NNᶜ = 0 → MeasurableSet D → MeasurableSet D' → (∀ x, ρ 1 x = x) → (∀ g h x, ρ (g * h) x = ρ g (ρ h x)) → (∀ g, ∀ x ∈ NN, ρ g x ∈ NN) → (∀ g, MeasurePreserving (ρ g) μ μ) → (∀ x ∈ NN, ∃! g : G, ρ g x ∈ D) → (∀ x ∈ NN, ∃! g : G, ρ g x ∈ D') → μ D = μ D' := by sorry
