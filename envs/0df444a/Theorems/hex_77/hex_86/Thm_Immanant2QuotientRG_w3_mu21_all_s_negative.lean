-- Prove2me | Theorems.hex_77.hex_86.Thm_Immanant2QuotientRG_w3_mu21_all_s_negative
-- name    : Immanant2QuotientRG.w3_mu21_all_s_negative
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:09:36.994758+00:00
-- url     : https://prove2.me/theorems/7786addf-b923-50ac-a720-601df956cbe2
-- title:
--   W3 mu21 all s negative: Theorem 20 (COMPLETE w=3, mu=(2,1), BOTH PARITIES: Delta_3(s) < 0 FOR ALL s >= 1):
-- statement:
--   Theorem 20 (COMPLETE w=3, mu=(2,1), BOTH PARITIES: Delta_3(s) < 0 FOR ALL s >= 1):
--       For every s = t + 1 (t : Nat), all factors of -Delta_3(s) are strictly positive.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant2QuotientRG.w3_mu21_all_s_negative` from `src/Immanant2QuotientRG.lean` (`ARR-2026-7ZD86H248892ZVHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean#L390-L408

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem Immanant2QuotientRG.w3_mu21_all_s_negative (t : Nat) :
    let s : Int := (t : Int) + 1
    0 < 2 * s - 1 ∧ 0 < 2 * s + 3 ∧
    0 < s * s + s + 6 ∧ 0 < s * s + s + 2 ∧
    0 < s * s + s + 8 ∧ 0 < s * s + s + 4 ∧
    0 < evalPoly w3_21_even_core s ∧
    0 < evalPoly w3_21_odd_core s := by sorry
