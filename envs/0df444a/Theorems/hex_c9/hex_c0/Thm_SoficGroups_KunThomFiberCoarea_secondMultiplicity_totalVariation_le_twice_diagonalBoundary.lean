-- Prove2me | Theorems.hex_c9.hex_c0.Thm_SoficGroups_KunThomFiberCoarea_secondMultiplicity_totalVariation_le_twice_diagonalBoundary
-- name    : SoficGroups.KunThomFiberCoarea.secondMultiplicity_totalVariation_le_twice_diagonalBoundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:23.501339+00:00
-- url     : https://prove2.me/theorems/c9c0e1aa-e5e0-4c34-88a7-af8a5ea5386a
-- title:
--   SoficGroups.KunThomFiberCoarea.secondMultiplicity_totalVariation_le_twice_diagonalBoundary
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.KunThomFiberCoarea

theorem SoficGroups.KunThomFiberCoarea.secondMultiplicity_totalVariation_le_twice_diagonalBoundary
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (σ : ι → Equiv.Perm V) (U : Finset (V × V)) :
    (∑ i : ι, ∑ x : V,
      Nat.dist (secondMultiplicity U (σ i x))
        (secondMultiplicity U x)) ≤
          2 * SoficGroups.boundary
            (fun i => (σ i).prodCongr (σ i)) U := by sorry
