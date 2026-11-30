-- Prove2me | Theorems.hex_7a.hex_9e.Thm_SoficGroups_KunResidualExpanderDecomposition_completeCleanFinpartition_half_expansion
-- name    : SoficGroups.KunResidualExpanderDecomposition.completeCleanFinpartition_half_expansion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:27.241177+00:00
-- url     : https://prove2.me/theorems/7a9efddd-0f5d-4b57-9574-33a14ab618d4
-- title:
--   SoficGroups.KunResidualExpanderDecomposition.completeCleanFinpartition_half_expansion
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.KunResidualExpanderDecomposition
open Filter Topology
open scoped BigOperators symmDiff

theorem SoficGroups.KunResidualExpanderDecomposition.completeCleanFinpartition_half_expansion
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (B : Finset V)
    (P : Finpartition (Finset.univ \ B)) (γ : ℝ)
    (hexpand : ∀ C ∈ P.parts, ∀ E : Finset V, E ⊆ C →
      2 * E.card ≤ C.card →
        γ * (E.card : ℝ) ≤ (SoficGroups.boundary σ E : ℝ)) :
    ∀ C ∈ (completeCleanFinpartition B P).parts,
      ∀ E : Finset V, E ⊆ C →
        2 * E.card ≤ C.card →
          γ * (E.card : ℝ) ≤ (SoficGroups.boundary σ E : ℝ) := by sorry
