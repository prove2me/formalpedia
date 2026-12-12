-- Prove2me | Theorems.hex_68.hex_40.Thm_Immanant2QuotientRG_minimal_open_dimension_raised_to_24
-- name    : Immanant2QuotientRG.minimal_open_dimension_raised_to_24
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:08:31.8265+00:00
-- url     : https://prove2.me/theorems/6840cae1-b1b4-51b2-8014-f12e51514457
-- title:
--   Minimal open dimension raised to 24: Theorem 26 (MINIMAL REMAINING OPEN DIMENSION FOR OPEN PROBLEM 8.1):
-- statement:
--   Theorem 26 (MINIMAL REMAINING OPEN DIMENSION FOR OPEN PROBLEM 8.1):
--       With s <= 3 (all w), w <= 4 (all s, proved here), and n <= 22 (all lambda) settled,
--       every remaining open partition has s >= 4, w >= 5, and n = s*(s+1)/2 + 2*w >= 23,
--       which forces n >= 24 (achieved uniquely at s=4, w=7 -> n=24 and s=5, w=5 -> n=25)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant2QuotientRG.minimal_open_dimension_raised_to_24` from `src/Immanant2QuotientRG.lean` (`ARR-2026-7ZD86H248892ZVHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean#L509-L525

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem Immanant2QuotientRG.minimal_open_dimension_raised_to_24 (s w : Nat) (hs : 4 ≤ s) (hw : 5 ≤ w)
    (hn : 23 ≤ s * (s + 1) / 2 + 2 * w) :
    24 ≤ s * (s + 1) / 2 + 2 * w := by sorry
