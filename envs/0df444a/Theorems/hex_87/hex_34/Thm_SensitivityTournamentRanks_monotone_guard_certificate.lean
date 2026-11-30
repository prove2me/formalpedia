-- Prove2me | Theorems.hex_87.hex_34.Thm_SensitivityTournamentRanks_monotone_guard_certificate
-- name    : SensitivityTournamentRanks.monotone_guard_certificate
-- status  : Proved
-- author  : @Igor Valuev
-- created : 2026-11-27T21:39:06.957901+00:00
-- url     : https://prove2.me/theorems/87342f72-4710-5a3a-9205-f51da242392a
-- title:
--   A threshold certificate for monotone two-socket guards
-- statement:
--   Let a loopless regular tournament have $K$ vertices, with two input levels at each vertex. An edge failure may be any monotone function of its two destination levels that includes the ordinary designated-socket threshold. A row wins if its failure count is at most $q$ and its two levels pass the nondecreasing target thresholds at that count. At every input, there is a set of at most $K+2(q+1)(q+2)$ threshold queries whose answers determine whether any row wins. The winning and losing inputs use the same bound.
-- source:
--   Original tournament certificate analysis for the Reach 2.15 mission. Uses the two-child guarded tournament model of the published 22-rank family, with the edge predicates specified here. https://prove2.me/theorems/735f6c78-5b75-4a99-ac8d-7de72c3b0046

import Definitions.hex_6b.hex_45.Def_SensitivityTournamentRankRules
open SensitivityTournamentRanks SensitivityTournamentRanks.MonotoneGuard
open scoped Classical

theorem SensitivityTournamentRanks.monotone_guard_certificate  {V : Type} [Fintype V] (G : Rule V) (loop : ∀ v,¬G.arc v v)
    (orient : ∀ v w,v≠w → (G.arc v w ↔ ¬G.arc w v)) (d : ℕ)
    (degree : ∀ v,(Finset.univ.filter (G.arc v)).card ≤ d) (cap : 2*d+1 ≤ Fintype.card V)
    (x : Input V) :
    ∃ U : Finset (Query V), U.card ≤ Fintype.card V+2*((G.q+1)*(G.q+2)) ∧
      ∀ y,agrees x y U → ((∃ v,wins G x v) ↔ ∃ v,wins G y v) := by sorry
