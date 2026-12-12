-- Prove2me | Theorems.hex_4a.hex_94.Thm_AlonTarsiOhbaExtremal_foldl_mul_left
-- name    : AlonTarsiOhbaExtremal.foldl_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:46:33.249228+00:00
-- url     : https://prove2.me/theorems/4a94905d-24fd-5f17-aa65-a950e7d782d9
-- title:
--   Foldl mul left (ARR-2026-041XT6CP8F9NR86C)
-- statement:
--   Formalized theorem `AlonTarsiOhbaExtremal.foldl_mul_left` from **Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi-Ohba Closure for m_1 <= 6** (`ARR-2026-041XT6CP8F9NR86C`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L407-L413

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.foldl_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    (List.range n).foldl (fun acc x => acc + c * f x) 0
      = c * (List.range n).foldl (fun acc x => acc + f x) 0 := by sorry
