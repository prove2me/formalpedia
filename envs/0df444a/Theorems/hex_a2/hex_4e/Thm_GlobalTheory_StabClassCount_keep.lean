-- Prove2me | Theorems.hex_a2.hex_4e.Thm_GlobalTheory_StabClassCount_keep
-- name    : GlobalTheory.StabClassCount.keep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:13.6201+00:00
-- url     : https://prove2.me/theorems/a24ee048-1087-5828-b2ce-29bad31f440e
-- title:
--   Stab Class Count: keep
-- statement:
--   The Stab Class Count construction uses the keep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedCountLatticeStabilizers.lean#L35-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedCountLatticeStabilizers.lean#L35-L56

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

theorem GlobalTheory.StabClassCount.keep (htf : ∀ i (x : V i), m • x = 0 → x = 0)
    (happ : ∀ v, ∀ y ∈ Λ v, ∃ x, (∃ z ∈ Λ v, φ v x = y + m ^ 2 • z) ∧ ∀ u, u ≠ v → ∃ z ∈ Λ u, φ u x = m ^ 2 • z)
    {g x : G} (hg : ∀ v, ∀ y ∈ Λ v, m • ρ v g y ∈ Λ v ∧ m • ρ v g⁻¹ y ∈ Λ v)
    (hx : ∀ v, ∀ y ∈ Λ v, m • ρ v x y ∈ Λ v ∧ m • ρ v x⁻¹ y ∈ Λ v)
    (e : sub Λ φ ρ m g ≤ sub Λ φ ρ m x) (v : ι) {y : V v} (hy : y ∈ Λ v) : ρ v (x⁻¹ * g) y ∈ Λ v := by sorry
