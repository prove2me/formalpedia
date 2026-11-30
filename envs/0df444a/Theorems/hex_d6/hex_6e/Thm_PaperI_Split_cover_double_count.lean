-- Prove2me | Theorems.hex_d6.hex_6e.Thm_PaperI_Split_cover_double_count
-- name    : PaperI.Split.cover_double_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:47:58.561484+00:00
-- url     : https://prove2.me/theorems/d66ec1b8-5b5f-5c0c-8a19-a3d0ae0c146e
-- title:
--   Split: cover double count
-- statement:
--   The Split construction uses the cover double count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L925-L938
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L925-L938

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)

theorem PaperI.Split.cover_double_count (hp : 3 ≤ G.p) {z : CliqueEdge G → ℝ} (hz : ResidualCover G z) :
    (Nat.choose G.p 3 : ℝ) ≤ ((G.p : ℝ) - 2) * ∑ e, z e := by sorry
