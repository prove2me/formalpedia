-- Prove2me | Theorems.hex_d0.hex_d2.Thm_Prove2MeBraunBrueggeMaximum_global_maximum
-- name    : Prove2MeBraunBrueggeMaximum.global_maximum
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:37:49.884848+00:00
-- url     : https://prove2.me/theorems/d0d2893f-07a9-5d4c-afd3-dd42ccdb1de4
-- title:
--   Uniform maximum and attainment
-- statement:
--   Every connected simple graph on n≥4 vertices with n+1 edges has at most the benchmark number of facets, and such a graph attains the benchmark for every n. [Original source](https://cs.uwaterloo.ca/journals/JIS/VOL26/Braun/braun6.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/braun-bruegge-bicyclic-facets/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/braun-bruegge-bicyclic-facets/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/BraunBrueggeBicyclicMaximum.lean)
-- source:
--   Braun and Bruegge, Facets of Symmetric Edge Polytopes for Graphs with Few Edges, Definition 12 and Conjectures 13 and 32, https://cs.uwaterloo.ca/journals/JIS/VOL26/Braun/braun6.pdf

import Definitions.hex_98.hex_d4.Def_Prove2MeBraunBrueggeMaximum

open Prove2MeBraunBrueggeMaximum

open scoped BigOperators

theorem Prove2MeBraunBrueggeMaximum.global_maximum (n : ℕ) (_hn : 4 ≤ n) :
    (∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard = n+1 →
      facetCount G ≤ benchmark (n+1)) ∧
    (∃ G : SimpleGraph (Fin n), G.Connected ∧ G.edgeSet.ncard = n+1 ∧
      facetCount G = benchmark (n+1)) := by sorry
