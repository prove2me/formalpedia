-- Prove2me | Theorems.hex_8b.hex_b0.Thm_AlonTarsiOhbaExtremal_mod3_ray_never_central_tight
-- name    : AlonTarsiOhbaExtremal.mod3_ray_never_central_tight
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:44:54.697174+00:00
-- url     : https://prove2.me/theorems/8bb000a5-6886-5f48-9638-752bb8f78b7b
-- title:
--   Mod3 ray never central tight: Theorem 3b (Universal Mod-3 Obstruction for K_{a+1, 2a+1, m} when 3 does not divide a):
-- statement:
--   Theorem 3b (Universal Mod-3 Obstruction for K_{a+1, 2a+1, m} when 3 does not divide a):
--       For ALL a with a % 3 != 0 and ALL c, e = (2a^2+1)+(ac+1)+(2ac+1) == 2 (mod 3),
--       so K_{a+1, 2a+1, m} is NEVER central-tight and satisfies Conjecture `conj:M` unconditionally!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.mod3_ray_never_central_tight` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L346-L366

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.mod3_ray_never_central_tight (a c : Nat) (ha : a % 3 ≠ 0) :
    ((a * (2 * a) + 1) + (a * c + 1) + ((2 * a) * c + 1)) % 3 = 2 := by sorry
