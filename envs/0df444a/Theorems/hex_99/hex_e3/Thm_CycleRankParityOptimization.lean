-- Prove2me | Theorems.hex_99.hex_e3.Thm_CycleRankParityOptimization
-- name    : CycleRankParityOptimization
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:26:03.979471+00:00
-- url     : https://prove2.me/theorems/99e336cd-3da2-5bb4-9e75-2a03f7c3a0a4
-- title:
--   Cycle-rank bound for minimum-cost parity assignments
-- statement:
--   In a finite graph in which every edge has an endpoint on the distinguished variable side, a spanning forest leaves exactly r = |edges| - |vertices| + |components| edges. At most r variables meet all these edges; deleting them leaves a forest. Given a rooted incidence forest with extra edges, pinning the variable endpoints of those edges and applying the two-state tree recurrence finds the minimum integer cost or detects infeasibility. The stated abstract operation count is at most 2^r(1 + 14s), where r is the number of extra edges and s is the encoded incidence size.
-- source:
--   Formalized research result, inventory entry P06-19.

import Definitions.hex_1f.hex_c9.Def_B66P0619
open ParityForest
open scoped BigOperators
open ParityForest

theorem CycleRankParityOptimization : (∀ {U : Type} [Fintype U] (G : SimpleGraph U) [Fintype G.edgeSet] (side : Set U), coversVariables G side → ∃ (F : SimpleGraph U) (S : Finset U), F≤G ∧ F.IsAcyclic ∧ F.Reachable=G.Reachable ∧ Nat.card (G.edgeSet \ F.edgeSet : Set (Sym2 U))=excess G ∧ (↑S : Set U)⊆side ∧ S.card≤excess G ∧ (∀ e ∈ G.edgeSet \ F.edgeSet, ∃ v ∈ S, v∈e) ∧ (G.induce ((↑S : Set U)ᶜ)).IsAcyclic) ∧ (∀ {V C : Type} [DecidableEq V] [DecidableEq C] (F : Forest V C) (p : V→Bool→Price) (g : C→Bool) (E : Finset (V×C)), separated F → (∀ e∈E,e.1∈forestVars F) → optimal (allowedCosts F p g E) (solve F p g E (E.image Prod.fst)) ∧ enumerationWork F E (E.image Prod.fst)≤2^E.card*(1+14*incidenceSize F E)) := by sorry
