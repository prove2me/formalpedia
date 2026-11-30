-- Prove2me | Theorems.hex_56.hex_67.Thm_CliqueRemoval_card_cliqueFinset_ge_of_mem_reduced
-- name    : CliqueRemoval.card_cliqueFinset_ge_of_mem_reduced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:18:44.53472+00:00
-- url     : https://prove2.me/theorems/5667808e-e936-4008-b8c1-76ece1308fec
-- title:
--   Clique Removal: card clique Finset ge of mem reduced
-- statement:
--   An `r`-clique of the reduced graph yields many `r`-cliques of `G`.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueRemoval.lean#L108-L144
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueRemoval.lean#L108-L144

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueRemoval
variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)}

theorem CliqueRemoval.card_cliqueFinset_ge_of_mem_reduced {r B : ℕ} {ε η d : ℝ} (hη : 0 < η) (hd : 0 < d)
    (hηd : 2 * r * η ≤ d ^ (r - 1)) (hdη : d + η ≤ ε / 4) (hP₁ : P.IsEquipartition)
    (hP₃ : #P.parts ≤ B) {t : Finset α}
    (ht : (G.regularityReduced P η (ε / 4)).IsNClique r t) :
    d ^ r.choose 2 / 2 ^ r * (card α / (2 * B : ℝ)) ^ r ≤ #(G.cliqueFinset r) := by sorry
