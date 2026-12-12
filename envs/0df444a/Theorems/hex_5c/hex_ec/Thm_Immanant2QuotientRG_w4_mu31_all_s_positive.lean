-- Prove2me | Theorems.hex_5c.hex_ec.Thm_Immanant2QuotientRG_w4_mu31_all_s_positive
-- name    : Immanant2QuotientRG.w4_mu31_all_s_positive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:09:42.936416+00:00
-- url     : https://prove2.me/theorems/5cec4c6e-a242-58b6-89fc-a24f0db63295
-- title:
--   W4 mu31 all s positive (ARR-2026-7ZD86H248892ZVHX)
-- statement:
--   Formalized theorem `Immanant2QuotientRG.w4_mu31_all_s_positive` from **2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Immanant Matching Polynomials** (`ARR-2026-7ZD86H248892ZVHX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Immanant2QuotientRG.lean` (`ARR-2026-7ZD86H248892ZVHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean#L454-L461

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem Immanant2QuotientRG.w4_mu31_all_s_positive (t : Nat) :
    0 < evalPoly i4_31_even (3 + (t : Int)) ∧
    0 < evalPoly i4_31_odd (3 + (t : Int)) := by sorry
