-- Prove2me | Theorems.hex_5a.hex_9d.Thm_GlobalTheory_MassOrth_exists_orth_gens
-- name    : GlobalTheory.MassOrth.exists_orth_gens
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T03:32:12.954558+00:00
-- url     : https://prove2.me/theorems/5a9d8ac7-f7fd-4e58-8ad8-a4b0299dcbb0
-- title:
--   Mass Orth: exists orth gens
-- statement:
--   The Mass Orth construction uses the exists orth gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMaxVector.lean#L95-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMaxVector.lean#L95-L174

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_75.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMaxVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.MassOrth
variable {K V Γ : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem GlobalTheory.MassOrth.exists_orth_gens [FiniteDimensional K V] (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) (θ : K)
    (hθ : θ ∈ biInt v) (hθ' : v (θ - star θ) = 1) (n : ℕ) :
    ∀ (Λ : Submodule (biInt v) V), Λ.FG → Module.finrank K (Submodule.span K (Λ : Set V)) = n →
      (∀ x ∈ Λ, (∀ y ∈ Λ, h x y = 0) → x = 0) →
      ∃ (m : ℕ) (e : Fin m → V), (∀ i l, i ≠ l → h (e i) (e l) = 0) ∧ (∀ i, h (e i) (e i) ≠ 0) ∧
        Submodule.span (biInt v) (Set.range e) = Λ := by sorry
