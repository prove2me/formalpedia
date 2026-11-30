-- Prove2me | Theorems.hex_6d.hex_c0.Thm_PaperI_Split_profile_convex_combo
-- name    : PaperI.Split.profile_convex_combo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:46:49.298264+00:00
-- url     : https://prove2.me/theorems/6dc078cd-fe08-53f5-b1d2-bd4a4805370e
-- title:
--   Split: profile convex combo
-- statement:
--   The Split construction uses the profile convex combo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L407-L431
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L407-L431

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

theorem PaperI.Split.profile_convex_combo (hq : 0 < G.q) :
    (∑ S ∈ Profiles G, ((nS G S : ℝ) / (G.q : ℝ))) = 1 ∧
    (∀ e, kappa G e = ∑ S ∈ Profiles G, ((nS G S : ℝ) / (G.q : ℝ)) * kappaS G S e) := by sorry
