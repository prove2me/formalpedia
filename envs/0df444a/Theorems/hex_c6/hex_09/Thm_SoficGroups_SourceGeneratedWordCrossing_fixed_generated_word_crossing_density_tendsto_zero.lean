-- Prove2me | Theorems.hex_c6.hex_09.Thm_SoficGroups_SourceGeneratedWordCrossing_fixed_generated_word_crossing_density_tendsto_zero
-- name    : SoficGroups.SourceGeneratedWordCrossing.fixed_generated_word_crossing_density_tendsto_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:29.358829+00:00
-- url     : https://prove2.me/theorems/c609ae6b-c7e5-4001-8c8c-ecb975f8f41b
-- title:
--   SoficGroups.SourceGeneratedWordCrossing.fixed_generated_word_crossing_density_tendsto_zero
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.SourceGeneratedWordCrossing
open Filter Topology
open scoped BigOperators

theorem SoficGroups.SourceGeneratedWordCrossing.fixed_generated_word_crossing_density_tendsto_zero
    {G H : Type*} [Group G] [Group H]
    (A : SoficGroups.SoficApproximation G)
    (φ : H →* G) (S : Finset H)
    (hsymmetric : ∀ g ∈ S, g⁻¹ ∈ S)
    (hgenerates : Subgroup.closure (S : Set H) = ⊤)
    (Q : ∀ n, Finpartition
      (Finset.univ : Finset (Fin (A.model n).size)))
    (hboundary : Tendsto
      (fun n =>
        (∑ C ∈ (Q n).parts,
          (SoficGroups.boundary
            (fun i : ↥S => (A.model n).action (φ (i : H))) C : ℝ)) /
              (A.model n).size)
      atTop (nhds 0))
    (g : H) :
    Tendsto
      (fun n =>
        ((SoficGroups.partitionWordCrossing (Q n)
          ((A.model n).action (φ g))).card : ℝ) /
            (A.model n).size)
      atTop (nhds 0) := by sorry
