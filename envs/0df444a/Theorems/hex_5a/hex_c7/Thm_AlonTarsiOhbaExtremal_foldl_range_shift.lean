-- Prove2me | Theorems.hex_5a.hex_c7.Thm_AlonTarsiOhbaExtremal_foldl_range_shift
-- name    : AlonTarsiOhbaExtremal.foldl_range_shift
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:46:39.389507+00:00
-- url     : https://prove2.me/theorems/5ac7d1fa-1bbf-54bf-ae15-4367b2cd0b9c
-- title:
--   Foldl range shift (ARR-2026-041XT6CP8F9NR86C)
-- statement:
--   Formalized theorem `AlonTarsiOhbaExtremal.foldl_range_shift` from **Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi-Ohba Closure for m_1 <= 6** (`ARR-2026-041XT6CP8F9NR86C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L415-L422

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.foldl_range_shift (n : Nat) (f : Nat → Int) :
    (List.range (n + 1)).foldl (fun acc x => acc + f x) 0
      = f 0 + (List.range n).foldl (fun acc x => acc + f (x + 1)) 0 := by sorry
