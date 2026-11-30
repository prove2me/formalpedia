-- Prove2me | Theorems.hex_9f.hex_b6.Thm_GlobalTheory_StabClassCount_count
-- name    : GlobalTheory.StabClassCount.count
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:08.128396+00:00
-- url     : https://prove2.me/theorems/9fb69dca-89f2-5977-a4a4-fced280e5fb1
-- title:
--   Stab Class Count: count
-- statement:
--   The Stab Class Count construction uses the count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedCountLatticeStabilizers.lean#L58-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedCountLatticeStabilizers.lean#L58-L75

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationLatticeStatement
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountFiniteIndexSubgroupsStatement
import Definitions.hex_87.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountLatticeStabilizers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.StabClassCount
variable {ι A G : Type} [AddCommGroup A] [Group G] {V : ι → Type} [∀ i, AddCommGroup (V i)]
  (Λ : ∀ i, AddSubgroup (V i)) (φ : ∀ i, A →+ V i) (ρ : ∀ i, G →* AddMonoid.End (V i)) (m : ℕ)
variable {Λ φ ρ m}

theorem GlobalTheory.StabClassCount.count (hφ : ∀ i x, φ i x ∈ Λ i) (htf : ∀ i (x : V i), m • x = 0 → x = 0)
    (happ : ∀ v, ∀ y ∈ Λ v, ∃ x, (∃ z ∈ Λ v, φ v x = y + m ^ 2 • z) ∧ ∀ u, u ≠ v → ∃ z ∈ Λ u, φ u x = m ^ 2 • z)
    (T : Finset (AddSubgroup A)) (hT : ∀ H : AddSubgroup A, (∀ x, m ^ 2 • x ∈ H) → H ∈ T) :
    ∃ T' : Finset G, T'.card ≤ T.card ∧ ∀ g : G, (∀ v, ∀ y ∈ Λ v, m • ρ v g y ∈ Λ v ∧ m • ρ v g⁻¹ y ∈ Λ v) →
      ∃ x ∈ T', ∀ v y, y ∈ Λ v ↔ ρ v (x⁻¹ * g) y ∈ Λ v := by sorry
