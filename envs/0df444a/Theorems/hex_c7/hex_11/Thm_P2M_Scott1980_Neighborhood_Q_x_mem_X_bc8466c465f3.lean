-- Prove2me | Theorems.hex_c7.hex_11.Thm_P2M_Scott1980_Neighborhood_Q_x_mem_X_bc8466c465f3
-- name    : P2M_Scott1980_Neighborhood_Q_x_mem_X_bc8466c465f3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:25:42.129662+00:00
-- url     : https://prove2.me/theorems/c711e5c4-4c89-4554-a502-3fe11a741df7
-- title:
--   P2 M Scott1980 Neighborhood Q x mem X bc8466c465f3: P2 M Scott1980 Neighborhood Q x mem X bc8466c465f3
-- statement:
--   **`mem_X` for `Q'X r`.** Every `Q'X r n` is a `D'x`-neighbourhood — no consistency hypothesis on
--   `n` needed, since (a) every entry `r j` of the folded list is *unconditionally* `D'x.mem (UX (r j))`
--   by `hspec` (taking the trivial witness `j`), and (b) `toSubsystemSys_mem_foldl_Uinter` safely folds
--   any such list, landing on `D'x.master_mem` if `Uinter`'s dichotomy ever falls back.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise815.lean#L859-L872
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise815.lean#L859-L872

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_42.hex_41.Def_Scott1980_Neighborhood_Exercise815
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α}

theorem P2M_Scott1980_Neighborhood_Q_x_mem_X_bc8466c465f3 (r : ℕ → ℕ) (x : (SubD UComputablePresentation).Element)
    (hspec : ∀ i, (toSubsystemSys UComputablePresentation x).mem (UX i) ↔ ∃ n, r n = i) (n : ℕ) :
    (toSubsystemSys UComputablePresentation x).mem (Q'X r n) := by sorry

alias «Scott1980».«Neighborhood».«Q'x_mem_X» := P2M_Scott1980_Neighborhood_Q_x_mem_X_bc8466c465f3
