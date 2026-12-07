-- Prove2me | Theorems.hex_7e.hex_ba.Thm_GlobalTheory_LatticeHaar_haar_inv_and_aut_of_lattice
-- name    : GlobalTheory.LatticeHaar.haar_inv_and_aut_of_lattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T20:57:15.632234+00:00
-- url     : https://prove2.me/theorems/7eba3b1b-dab5-5d40-a004-90085bc1afd6
-- title:
--   Lattice Haar: haar inv and aut of lattice
-- statement:
--   The Lattice Haar construction uses the haar inv and aut of lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarInvAndAutOfLattice.lean#L7-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarInvAndAutOfLattice.lean#L7-L28

import Mathlib
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSemiMeasOfCovolOne
import Definitions.hex_1f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarInvAndAutOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.LatticeHaar

theorem GlobalTheory.LatticeHaar.haar_inv_and_aut_of_lattice : ∀ {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
    [MeasurableSpace N] [BorelSpace N] (ν : Measure N) [ν.IsHaarMeasure] (Λ : Subgroup N) [Countable Λ] (𝓕 : Set N),
    IsFundamentalDomain Λ 𝓕 ν → ν 𝓕 ≠ 0 → ν 𝓕 ≠ ⊤ →
    MeasurePreserving (fun u : N => u⁻¹) ν ν ∧
      ∀ α : N ≃* N, Continuous α → Continuous α.symm → (∀ x, α x ∈ Λ ↔ x ∈ Λ) → MeasurePreserving α ν ν := by sorry
