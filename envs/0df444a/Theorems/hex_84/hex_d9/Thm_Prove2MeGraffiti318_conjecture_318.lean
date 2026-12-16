-- Prove2me | Theorems.hex_84.hex_d9.Thm_Prove2MeGraffiti318_conjecture_318
-- name    : Prove2MeGraffiti318.conjecture_318
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:03.039176+00:00
-- url     : https://prove2.me/theorems/84d97284-ab9b-594c-b16b-8a0984e47c11
-- title:
--   Total dominating pairs and the common minimum size
-- statement:
--   If a graph is connected of order at least two and the number of missing edges is at most the number of vertices at even distance from some vertex, every total dominating set contains a totally dominating edge, each inclusion-minimal total dominating set has size two, and the total domination number is two. [Original source](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/graffiti-pc-318/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/Graffiti318.lean)
-- source:
--   Ermelinda DeLaViña, Written on the Wall II, Graffiti.pc Conjecture 318, https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json

import Definitions.hex_45.hex_ab.Def_Prove2MeGraffiti318

open Prove2MeGraffiti318

open scoped BigOperators

theorem Prove2MeGraffiti318.conjecture_318 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (_hconnected : G.Connected) (_horder : 2 ≤ Fintype.card V)
    (_hbound : ∃ v : V, missingEdgeCount G ≤ evenDistanceCount G v) :
    (∀ D : Finset V, TotalDominates G D →
      ∃ a b : V, a ∈ D ∧ b ∈ D ∧ G.Adj a b ∧ TotalDominates G {a,b}) ∧
    (∀ D : Finset V, MinimalTotalDominates G D → D.card = 2) ∧
    sInf {n : ℕ | ∃ D : Finset V, TotalDominates G D ∧ D.card = n} = 2 := by sorry
