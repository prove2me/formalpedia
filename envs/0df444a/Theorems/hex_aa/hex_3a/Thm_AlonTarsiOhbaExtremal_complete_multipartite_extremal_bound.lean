-- Prove2me | Theorems.hex_aa.hex_3a.Thm_AlonTarsiOhbaExtremal_complete_multipartite_extremal_bound
-- name    : AlonTarsiOhbaExtremal.complete_multipartite_extremal_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:46:09.840129+00:00
-- url     : https://prove2.me/theorems/aa3a79fa-b9c7-5756-bdf4-800c68dfe831
-- title:
--   Complete multipartite extremal bound: Theorem 1 (Complete Unconditional Resolution of Sikora's Open Question 3 `q:extremal`):
-- statement:
--   Theorem 1 (Complete Unconditional Resolution of Sikora's Open Question 3 `q:extremal`):
--       For EVERY n-vertex graph with proper chi-colouring (chi >= 2, class sizes m_i and ms),
--       Lemma `lem:halfdeg` on M^+(m_1,...,m_chi) yields:
--         sum_{j != i} ceil(((m_i-1)(m_j-1)+1)/2) + 1 - chi
--           <= (n - chi)^2 / 8
--           <= (n - 2)^2 / 8
--           =  f(K_{ceil(n/2), floor(n/2)}).
--       Hence F(n) = f(K_{ceil(n/2), floor(n/2)}) EXACTLY for every n >= 2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.complete_multipartite_extremal_bound` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L147-L200

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.complete_multipartite_extremal_bound (n chi mi : Nat) (ms : List Nat)
    (hchi : 2 ≤ chi) (hmi : 1 ≤ mi) (hpos : ∀ m ∈ ms, 1 ≤ m)
    (hlen : ms.length = chi - 1) (hsum : mi + ms.sum = n) :
    (ms.map (fun mj => ((mi - 1) * (mj - 1) + 2) / 2)).sum + 1 - chi ≤ ((n - chi) * (n - chi)) / 8 ∧
    ((n - chi) * (n - chi)) / 8 ≤ (((n + 1) / 2 - 1) * (n / 2 - 1)) / 2 := by sorry
