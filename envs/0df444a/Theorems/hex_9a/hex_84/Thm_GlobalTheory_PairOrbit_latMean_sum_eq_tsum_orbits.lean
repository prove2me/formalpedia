-- Prove2me | Theorems.hex_9a.hex_84.Thm_GlobalTheory_PairOrbit_latMean_sum_eq_tsum_orbits
-- name    : GlobalTheory.PairOrbit.latMean_sum_eq_tsum_orbits
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:12:48.461658+00:00
-- url     : https://prove2.me/theorems/9a848217-e095-54f1-b528-38a134414cef
-- title:
--   Pair Orbit: lat Mean sum eq tsum orbits
-- statement:
--   The Pair Orbit construction uses the lat Mean sum eq tsum orbits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeMeanSumEqTsumPairOrbits.lean#L383-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeMeanSumEqTsumPairOrbits.lean#L383-L460

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_59.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmallEqZero
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableTranslatedLatticeFunctionsStatement
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSumEqTsumPairOrbits
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.PairOrbit
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
attribute [local instance] GlobalTheory.PairOrbit.countable_GL
attribute [local instance] GlobalTheory.PairOrbit.countable_field
attribute [local instance] GlobalTheory.PairOrbit.countable_cls
attribute [local instance] GlobalTheory.PairOrbit.countable_ideal

theorem GlobalTheory.PairOrbit.latMean_sum_eq_tsum_orbits : ∀ (E : Type) [Field E] [NumberField E], IsTotallyComplex E → ∀ k : ℕ, ∀ Lf : Ideal (𝓞 E) → Submodule (𝓞 E) (Fin k → E) → Submodule (𝓞 E) (Fin (k + 1) → E), (∀ 𝔞 Λ' y, y ∈ Lf 𝔞 Λ' ↔ (∀ t ∈ 𝔞, (t : E) * y 0 ∈ (algebraMap (𝓞 E) E).range) ∧ Fin.tail y ∈ Λ') → ∀ (w : ℝ → ENNReal) (Φ : VecInf E (k + 1) → ENNReal), Measurable w → Measurable Φ → latMean E (k + 1) (fun L => w (covAt E (k + 1) L) * ∑' x : {x : VecInf E (k + 1) // x ∈ L ∧ x ≠ 0}, Φ x.1) = ∑' 𝔞 : {𝔞 : Ideal (𝓞 E) // 𝔞 ≠ ⊥}, ∑' c : Quot (fun Λ Λ' : {Λ : Submodule (𝓞 E) (Fin k → E) // Submodule.IsLattice E Λ} => ∃ γ : GL (Fin k) E, ∀ y, (γ : Matrix (Fin k) (Fin k) E) *ᵥ y ∈ Λ'.1 ↔ y ∈ Λ.1), covol {x | x ∈ autGL E (k + 1) (Lf 𝔞.1 (Quot.out c).1) ∧ ∀ w a, x w a 0 = if a = 0 then 1 else 0} ((haarGL E (k + 1)).withDensity fun g => w (covAt E (k + 1) (latAt E (k + 1) (Lf 𝔞.1 (Quot.out c).1) g)) * Φ (fun u a => (Matrix.of (g u))⁻¹ a 0)) {g | 0 < detNorm E (k + 1) g} := by sorry
