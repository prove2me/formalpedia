-- Prove2me | Theorems.hex_61.hex_e5.Thm_GlobalTheory_LocAzumaya_exists_coords_of_mem_locOrder
-- name    : GlobalTheory.LocAzumaya.exists_coords_of_mem_locOrder
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:49:55.763777+00:00
-- url     : https://prove2.me/theorems/61e54926-83c6-5b01-9160-558d9ba2ed9b
-- title:
--   Loc Azumaya: exists coords of mem loc Order
-- statement:
--   The Loc Azumaya construction uses the exists coords of mem loc Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOrderTensorPadicIsAzumayaAlmostAll.lean#L49-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOrderTensorPadicIsAzumayaAlmostAll.lean#L49-L108

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_72.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsScalarTowerCenAlgebra
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CycleListPermInvariant
import Definitions.hex_67.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveIffIsUnitDet
import Definitions.hex_de.hex_54.Def_GroundTheory_Brauer_IsBrauerEquivalentIffNonemptyAlgEquiv
import Definitions.hex_dd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderTensorPadicIsAzumayaAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory.LKInvGood Module
open GlobalTheory GlobalTheory.LocAzumaya

theorem GlobalTheory.LocAzumaya.exists_coords_of_mem_locOrder : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (F B : Type) [Field F] [NumberField F] [Ring B] [Algebra F B] [Algebra ℚ B]
    [IsScalarTower ℚ F B] (Λ : Subring B) (ι : Type) [Fintype ι] (e : Module.Basis ι F B),
    (∀ i, e i ∈ Λ) → (∀ x ∈ Λ, ∀ k, (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] e.repr x k ∈ cenOrder ℓ F) →
    ∀ y ∈ locOrder ℓ Λ, ∃ c : ι → ℚ_[ℓ] ⊗[ℚ] F, (∀ i, c i ∈ cenOrder ℓ F) ∧
      y = ∑ i, cenMap ℓ F B (c i) * ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] e i) := by sorry
