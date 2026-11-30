-- Prove2me | Theorems.hex_70.hex_82.Thm_GlobalTheory_PairOrbit_covol_eq_lintegral
-- name    : GlobalTheory.PairOrbit.covol_eq_lintegral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:12:47.85403+00:00
-- url     : https://prove2.me/theorems/70825c5c-c688-578a-9c89-97ea8c9f47cd
-- title:
--   Pair Orbit: covol eq lintegral
-- statement:
--   The Pair Orbit construction uses the covol eq lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeMeanSumEqTsumPairOrbits.lean#L219-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeMeanSumEqTsumPairOrbits.lean#L219-L246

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
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
attribute [local instance] GlobalTheory.PairOrbit.countable_GL

theorem GlobalTheory.PairOrbit.covol_eq_lintegral (S : Subgroup (GL (Fin j) E)) (Γ : Set (MatInf E j))
    (hΓ : ∀ x, x ∈ Γ ↔ ∃ γ ∈ S, emb γ = x) (D : Set (MatInf E j)) (hD : MeasurableSet D)
    (hDU : D ⊆ {g | 0 < detNorm E j g})
    (hs : ∀ g, 0 < detNorm E j g → ∃! γ : GL (Fin j) E, γ ∈ S ∧ emb γ * g ∈ D)
    (F : MatInf E j → ENNReal) (hF : ∀ γ ∈ S, ∀ g, F (emb γ * g) = F g) :
    covol Γ ((haarGL E j).withDensity F) {g | 0 < detNorm E j g} = ∫⁻ g in D, F g ∂(haarGL E j) := by sorry
