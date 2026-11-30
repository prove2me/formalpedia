-- Prove2me | Theorems.hex_b3.hex_a6.Thm_GlobalTheory_TamUnf_exists_haar_prod
-- name    : GlobalTheory.TamUnf.exists_haar_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:08:32.006876+00:00
-- url     : https://prove2.me/theorems/b3a6cad3-7a33-5bd9-91b1-373ff38dc701
-- title:
--   Tam Unf: exists haar prod
-- statement:
--   The Tam Unf construction uses the exists haar prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHaarProd.lean#L29-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHaarProd.lean#L29-L53

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField MeasureTheory
open scoped TensorProduct ENNReal Pointwise
open GlobalTheory GlobalTheory.TamUnf

theorem GlobalTheory.TamUnf.exists_haar_prod {G A H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (μ₀ : Measure A) [μ₀.IsHaarMeasure] (e : G ≃ₜ* A × H) {K : Set H} (hKo : IsOpen K) (hKc : IsCompact K)
    (hK1 : (1 : H) ∈ K) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    ∃ μ : Measure G, μ.IsHaarMeasure ∧ ∀ B : Set A, MeasurableSet B → ∀ t : H,
      μ (e ⁻¹' (B ×ˢ (t • K))) = μ₀ B * c := by sorry
