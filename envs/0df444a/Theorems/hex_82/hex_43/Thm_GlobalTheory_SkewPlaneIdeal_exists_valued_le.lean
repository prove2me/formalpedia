-- Prove2me | Theorems.hex_82.hex_43.Thm_GlobalTheory_SkewPlaneIdeal_exists_valued_le
-- name    : GlobalTheory.SkewPlaneIdeal.exists_valued_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:04:56.542218+00:00
-- url     : https://prove2.me/theorems/8243c6c7-0668-5285-b93f-570b92876c5b
-- title:
--   Skew Plane Ideal: exists valued le
-- statement:
--   The Skew Plane Ideal construction uses the exists valued le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprime.lean#L23-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprime.lean#L23-L50

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_b3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfIntegralTraceStatement
import Definitions.hex_09.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDenominatorIntegralStatement
import Definitions.hex_d9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SkewPlaneIdeal

theorem GlobalTheory.SkewPlaneIdeal.exists_valued_le : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) (τ : E →ₐ[F] Fv F v) (n : ℕ) (L : Submodule (𝓞 E) (Fin n → E)) (c : Fin n → E)
    (S : Set E), (0 : E) ∈ S → (∀ z ∈ L, z ⬝ᵥ c ∈ S) → ∀ u ∈ splitLat τ L,
    ∃ s ∈ S, Valued.v (u ⬝ᵥ fun i => τ (c i)) ≤ Valued.v (τ s) := by sorry
