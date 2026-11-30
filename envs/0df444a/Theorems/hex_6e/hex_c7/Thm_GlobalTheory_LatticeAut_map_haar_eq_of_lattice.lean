-- Prove2me | Theorems.hex_6e.hex_c7.Thm_GlobalTheory_LatticeAut_map_haar_eq_of_lattice
-- name    : GlobalTheory.LatticeAut.map_haar_eq_of_lattice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:06:31.238524+00:00
-- url     : https://prove2.me/theorems/6ec72575-3463-4c3d-b226-9cf21ed09013
-- title:
--   Lattice Aut: map haar eq of lattice
-- statement:
--   The Lattice Aut construction uses the map haar eq of lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapHaarEqOfLattice.lean#L7-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapHaarEqOfLattice.lean#L7-L39

import Mathlib
import Definitions.hex_b7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapHaarEqOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.LatticeAut

theorem GlobalTheory.LatticeAut.map_haar_eq_of_lattice : ∀ (N : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [T2Space N] [MeasurableSpace N] [BorelSpace N] (Λ : Subgroup N) [Countable Λ] (ν : MeasureTheory.Measure N) [ν.IsHaarMeasure]
    (𝓕 : Set N), MeasureTheory.IsFundamentalDomain Λ 𝓕 ν → ν 𝓕 ≠ 0 → ν 𝓕 ≠ ⊤ →
    ∀ (φ : N ≃* N), Continuous φ → Continuous φ.symm → (∀ l ∈ Λ, φ l ∈ Λ) → (∀ l ∈ Λ, φ.symm l ∈ Λ) →
    MeasureTheory.Measure.map φ ν = ν := by sorry
