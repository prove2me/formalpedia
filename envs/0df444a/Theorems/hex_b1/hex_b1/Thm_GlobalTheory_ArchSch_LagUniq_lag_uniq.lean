-- Prove2me | Theorems.hex_b1.hex_b1.Thm_GlobalTheory_ArchSch_LagUniq_lag_uniq
-- name    : GlobalTheory.ArchSch.LagUniq.lag_uniq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:00:28.566191+00:00
-- url     : https://prove2.me/theorems/b1b1f1a9-e137-5ad3-8ab9-67b549ddf361
-- title:
--   Lag Uniq: lag uniq
-- statement:
--   The Lag Uniq construction uses the lag uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianInvariantFunctionalUnique.lean#L139-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianInvariantFunctionalUnique.lean#L139-L144

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_4a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalRestrictStatement
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantSchwartzUniqueStatement
import Definitions.hex_9b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzExtensionFromSubspaceStatement
import Definitions.hex_f2.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianTemperateGrowthStatement
import Definitions.hex_8e.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFunctionalUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
noncomputable section
open GlobalTheory GlobalTheory.ArchSch GlobalTheory.ArchSch.LagUniq

theorem GlobalTheory.ArchSch.LagUniq.lag_uniq : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (β : LinearMap.BilinForm ℝ Y),
    β.Nondegenerate → ∀ Λ : Submodule ℝ (Y × Y), (∀ l ∈ Λ, ∀ l' ∈ Λ, β l.1 l'.2 = β l'.1 l.2) →
    (∀ v : Y × Y, (∀ l ∈ Λ, β v.1 l.2 = β l.1 v.2) → v ∈ Λ) → ∀ ℓ ℓ' : SchwartzMap Y ℂ →L[ℂ] ℂ,
    (∀ l ∈ Λ, ∀ f g : SchwartzMap Y ℂ, ⇑g = sch β l.1 l.2 ⇑f → ℓ g = ℓ f) →
    (∀ l ∈ Λ, ∀ f g : SchwartzMap Y ℂ, ⇑g = sch β l.1 l.2 ⇑f → ℓ' g = ℓ' f) → ℓ ≠ 0 → ∃ c : ℂ, ℓ' = c • ℓ := by sorry
