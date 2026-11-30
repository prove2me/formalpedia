-- Prove2me | Theorems.hex_8a.hex_e2.Thm_GlobalTheory_PairOrbit_tsum_lintegral_le
-- name    : GlobalTheory.PairOrbit.tsum_lintegral_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:07:41.11503+00:00
-- url     : https://prove2.me/theorems/8ae272e6-6f52-58f8-9331-c831d754b7db
-- title:
--   Pair Orbit: tsum lintegral le
-- statement:
--   The Pair Orbit construction uses the tsum lintegral le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeMeanSumEqTsumPairOrbits.lean#L14-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeMeanSumEqTsumPairOrbits.lean#L14-L47

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_59.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmallEqZero
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableTranslatedLatticeFunctionsStatement
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSumEqTsumPairOrbits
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

theorem GlobalTheory.PairOrbit.tsum_lintegral_le {X G I J : Type} [MeasurableSpace X] [Countable G] [Countable I] [Countable J]
    (μ : Measure X) (t : G → X → X) (D : I → Set X) (D' : J → Set X) (f : I → X → ENNReal) (f' : J → X → ENNReal)
    (R : I → J → G → Prop) (ht : ∀ γ, MeasurePreserving (t γ) μ μ) (he : ∀ γ, MeasurableEmbedding (t γ))
    (hD : ∀ i, MeasurableSet (D i)) (hD' : ∀ j, MeasurableSet (D' j))
    (hf : ∀ i j γ, R i j γ → ∀ x ∈ D i, f i x = f' j (t γ x))
    (hc : ∀ i, ∀ x ∈ D i, ∃ j γ, R i j γ ∧ t γ x ∈ D' j)
    (hu : ∀ j i i' γ γ' x x', R i j γ → R i' j γ' → x ∈ D i → x' ∈ D i' → t γ x = t γ' x' → i = i' ∧ γ = γ') :
    ∑' i, ∫⁻ x in D i, f i x ∂μ ≤ ∑' j, ∫⁻ x in D' j, f' j x ∂μ := by sorry
