-- Prove2me | Theorems.hex_89.hex_17.Thm_PaperI_Split_pure_profile_ge
-- name    : PaperI.Split.pure_profile_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:47:53.566208+00:00
-- url     : https://prove2.me/theorems/8917697b-83b9-4e9a-83f3-cd88945d79de
-- title:
--   Split: pure profile ge
-- statement:
--   **Uniform pure-profile bound** `R(p,q) − p/2 ≤ M(κ^S)`, assembled from the dual certificate
--       via weak duality (citation-free).
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L841-L845
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L841-L845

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

theorem PaperI.Split.pure_profile_ge (S : Finset (Fin G.p)) (hS : S ∈ Profiles G) :
    ((Rq (G.p : ℚ) (G.q : ℚ) : ℚ) : ℝ) - (G.p : ℝ) / 2
      ≤ McovObj G (fun e => 1 - kappaS G S e) := by sorry
