-- Prove2me | Theorems.hex_d8.hex_2d.Thm_Furedi_exists_partition_symmDiff_le
-- name    : Furedi.exists_partition_symmDiff_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:23:11.318366+00:00
-- url     : https://prove2.me/theorems/d82ddfdf-1394-559c-be34-52c5f2171989
-- title:
--   Furedi: exists partition symm Diff le
-- statement:
--   **Füredi's theorem, edit-distance form.** Under the hypotheses of `furedi`, there is a
--   partition into `p` parts with at most `t` edges of `G` inside the parts, and `G` differs from the
--   complete `p`-partite graph on these parts in at most `3 t` edges.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Furedi.lean#L233-L249
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Furedi.lean#L233-L249

module
public import Mathlib
public import Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]

theorem Furedi.exists_partition_symmDiff_le (G : SimpleGraph V) {p t : ℕ} (hp : 0 < p)
    (hG : G.CliqueFree (p + 1)) (ht : (SimpleGraph.turanGraph (card V) p).edgeFinset.card ≤ G.edgeSet.ncard + t) :
    ∃ f : V → Fin p, (G \ (⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard ≤ t ∧
      (symmDiff G ((⊤ : SimpleGraph (Fin p)).comap f)).edgeSet.ncard ≤ 3 * t := by sorry
