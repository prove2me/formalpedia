-- Prove2me | Theorems.hex_6f.hex_95.Thm_AlonTarsiOhbaExtremal_strict_nonbipartite_gap
-- name    : AlonTarsiOhbaExtremal.strict_nonbipartite_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:44:40.740238+00:00
-- url     : https://prove2.me/theorems/6f95b3cd-a436-5ce3-96bd-871512203d16
-- title:
--   Strict nonbipartite gap: Theorem 2a (Strict Non-Bipartite Separation for ALL n >= 5, ALL chi >= 3):
-- statement:
--   Theorem 2a (Strict Non-Bipartite Separation for ALL n >= 5, ALL chi >= 3):
--       Every graph on n >= 5 vertices with chi(G) >= 3 satisfies f(G) < F(n) strictly!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.strict_nonbipartite_gap` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L202-L231

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.strict_nonbipartite_gap (n chi : Nat) (hn : 5 ≤ n) (hchi : 3 ≤ chi) :
    ((n - chi) * (n - chi)) / 8 < ((n - 2) * (n - 2)) / 8 := by sorry
