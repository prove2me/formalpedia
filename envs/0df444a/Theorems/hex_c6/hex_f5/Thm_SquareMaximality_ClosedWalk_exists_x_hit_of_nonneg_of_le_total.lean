-- Prove2me | Theorems.hex_c6.hex_f5.Thm_SquareMaximality_ClosedWalk_exists_x_hit_of_nonneg_of_le_total
-- name    : SquareMaximality.ClosedWalk.exists_x_hit_of_nonneg_of_le_total
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:30:45.642726+00:00
-- url     : https://prove2.me/theorems/c6f5cea2-1ee0-5231-a37d-1de892658bbf
-- title:
--   Closed Walk: exists x hit of nonneg of le total
-- statement:
--   A lazy nearest-neighbour horizontal path ending at or beyond `k ≥ 0`
--   visits `k`; vertical steps merely give zero horizontal increments.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L131-L168
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L131-L168

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.exists_x_hit_of_nonneg_of_le_total {n : ℕ} (ω : Word n) (k : ℤ)
    (hk : 0 ≤ k) (hle : k ≤ (total ω).1) :
    ∃ t ≤ n, (position ω t).1 = k := by sorry
