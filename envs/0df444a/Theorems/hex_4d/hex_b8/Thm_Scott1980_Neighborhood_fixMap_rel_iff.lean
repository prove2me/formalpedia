-- Prove2me | Theorems.hex_4d.hex_b8.Thm_Scott1980_Neighborhood_fixMap_rel_iff
-- name    : Scott1980.Neighborhood.fixMap_rel_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:50.678471+00:00
-- url     : https://prove2.me/theorems/4db83ae3-697d-4e78-971b-b9d76deeb264
-- title:
--   Neighborhood: fix Map rel iff
-- statement:
--   **The `fix` neighbourhood relation, chain form.** `(fix V).rel (Xenum c) (X_ℓ)` holds iff there is
--   a valid least-map chain from the master index reaching a neighbourhood inside `X_ℓ`. This is Scott's
--   "`⋂[X_{nᵢ}, X_{mᵢ}] fix X_ℓ` iff for some finite sequence …".
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L163-L171
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L163-L171

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
variable (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.fixMap_rel_iff (gN : ℕ → ℕ)
    (hgN : ∀ c, gN c = 1 ↔ (stepFun (funListOf P P (decodeList c))
      : Set (ApproximableMap V V)).Nonempty) (c ℓ : ℕ) :
    (fixMap V).rel (Xenum P P gN c) (P.X ℓ) ↔
      ∃ full : List ℕ,
        gStepsOK (toApproxMap ((funSpace V V).principal (Xenum_mem P P gN hgN c))) P P.masterIdx full
        ∧ P.X (gLastOf P.masterIdx full) ⊆ P.X ℓ := by sorry
