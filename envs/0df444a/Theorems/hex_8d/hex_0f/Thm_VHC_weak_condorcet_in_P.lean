-- Prove2me | Theorems.hex_8d.hex_0f.Thm_VHC_weak_condorcet_in_P
-- name    : VHC.weak_condorcet_in_P
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T01:34:15.25749+00:00
-- url     : https://prove2.me/theorems/8d0faf48-78a4-5ff9-88b5-e14894209fd0
-- title:
--   The raw weak Condorcet winner language is in P
-- statement:
--   In the full deterministic Cook-machine model, deciding whether a designated candidate weakly wins every pairwise contest in the given election is in P. The raw input encodes the candidate, candidate list, and voter profile. The language rejects malformed inputs; repeated and absent names in ballots follow the mission preference definition.
-- source:
--   VHC.WeakCondorcet in the electoral-control mission definitions, a condition shared by the existential and universal parts of the Young voter-control checkers.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
open CookPvsNP VHC

namespace VHC
theorem weak_condorcet_in_P : langOf (fun x : ℕ × List ℕ × List (List ℕ) =>
    WeakCondorcet x.2.1.toFinset x.2.2 x.1) ∈ CookPvsNP.P Sym := by sorry
end VHC
