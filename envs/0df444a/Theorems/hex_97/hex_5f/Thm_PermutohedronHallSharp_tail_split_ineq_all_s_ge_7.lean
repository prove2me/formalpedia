-- Prove2me | Theorems.hex_97.hex_5f.Thm_PermutohedronHallSharp_tail_split_ineq_all_s_ge_7
-- name    : PermutohedronHallSharp.tail_split_ineq_all_s_ge_7
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:28:05.459663+00:00
-- url     : https://prove2.me/theorems/975fc385-8107-54cb-a9d9-6bd9439c3a30
-- title:
--   Tail split ineq all s ge 7: **Universal Tail Split-Weight Inequality (ALL `s >= 7`):**
-- statement:
--   **Universal Tail Split-Weight Inequality (ALL `s >= 7`):**
--       With `w(2, s-2) = w(s-2, 2) = 75*(s-1)` (so `kappa(2, s-2) = 150 / s`),
--       `300 <= s * twoRhsA 2 (s - 2)` holds for EVERY `s >= 7`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutohedronHallSharp.tail_split_ineq_all_s_ge_7` from `lean/PermutohedronHallSharp.lean` (`ARR-2026-7BPERK0VQE8JCTNF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Pe", AIRR.SCIENCE record ARR-2026-7BPERK0VQE8JCTNF, https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/ (DOI: 10.5281/zenodo.24731785) — lean/PermutohedronHallSharp.lean#L153-L171

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem PermutohedronHallSharp.tail_split_ineq_all_s_ge_7 (s : Nat) (hs : s ≥ 7) :
    (300 : Int) ≤ Int.ofNat s * twoRhsA 2 (s - 2) := by sorry
