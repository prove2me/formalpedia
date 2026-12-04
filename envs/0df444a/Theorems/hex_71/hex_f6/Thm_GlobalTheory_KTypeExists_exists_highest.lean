-- Prove2me | Theorems.hex_71.hex_f6.Thm_GlobalTheory_KTypeExists_exists_highest
-- name    : GlobalTheory.KTypeExists.exists_highest
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:05:31.617395+00:00
-- url     : https://prove2.me/theorems/71f64966-e6f7-5a61-8bca-a3cba669250b
-- title:
--   KType Exists: exists highest
-- statement:
--   The KType Exists construction uses the exists highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactTypeInCompactStableSubmodule.lean#L391-L407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactTypeInCompactStableSubmodule.lean#L391-L407

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_10.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDerivedActionFiniteDimUnitaryRep
import Definitions.hex_f9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightCompactDominanceOfMemHighestWeightSpan
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.KTypeExists
open Formalism.REAL GlobalTheory.UnitaryDerived GlobalTheory.UnitaryHighestWeight
open Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {π : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)}

theorem GlobalTheory.KTypeExists.exists_highest [FiniteDimensional ℂ W] [Nontrivial W] (hs : SmoothOnGV ε π) (h1 : π 1 = 1)
    (hK : ∀ k ∈ Kset ε, ∀ x, inUJ ε x → π (k * x) = π k * π x) (hiso : ∀ g ∈ Kset ε, ∀ v, ‖π g v‖ = ‖v‖)
    (hirr : ∀ S : Submodule ℂ W, IsKStableOn ε π S → S = ⊥ ∨ S = ⊤) :
    ∃ Λ : Fin n → ℝ, (∃ v, v ≠ 0 ∧ IsWtOn (Kset ε) π Λ v) ∧
      ∀ (μ : Fin n → ℝ) (v : W), v ≠ 0 → IsWtOn (Kset ε) π μ v → CDom ε μ Λ := by sorry
