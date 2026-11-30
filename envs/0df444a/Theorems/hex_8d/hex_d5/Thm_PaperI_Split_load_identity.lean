-- Prove2me | Theorems.hex_8d.hex_d5.Thm_PaperI_Split_load_identity
-- name    : PaperI.Split.load_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:46:26.458067+00:00
-- url     : https://prove2.me/theorems/8dd5959d-b8c0-4133-b624-36be508141e0
-- title:
--   Split: load identity
-- statement:
--   **Lemma 3.1 (load identity).** `Σ_e κ_e = b_{≥2}/2`. Double counting: for each `v` with
--       `d_v ≥ 2`, the `C(d_v,2)` clique edges inside `N v` each contribute `1/(d_v−1)`, totaling
--       `d_v/2`; vertices with `d_v < 2` contribute nothing.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L185-L187
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L185-L187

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

theorem PaperI.Split.load_identity :
    (∑ e : CliqueEdge G, kappa G e) = (bge2 G : ℝ) / 2 := by sorry
