-- Prove2me | Theorems.hex_59.hex_49.Thm_Immanant2QuotientRG_evalPoly_nonneg_of_allNonneg
-- name    : Immanant2QuotientRG.evalPoly_nonneg_of_allNonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:09:07.600435+00:00
-- url     : https://prove2.me/theorems/59498cd5-e63a-5d08-8400-48056ae0c142
-- title:
--   Eval Poly nonneg of all Nonneg: Theorem 5 (UNIVERSAL NONNEGATIVITY OVER ALL Nat): If allNonneg p = true, then 0 <= evalPoly p (t : Int)
-- statement:
--   Theorem 5 (UNIVERSAL NONNEGATIVITY OVER ALL Nat): If allNonneg p = true, then 0 <= evalPoly p (t : Int).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant2QuotientRG.evalPoly_nonneg_of_allNonneg` from `src/Immanant2QuotientRG.lean` (`ARR-2026-7ZD86H248892ZVHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean#L186-L198

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem Immanant2QuotientRG.evalPoly_nonneg_of_allNonneg (p : List Int) (hp : allNonneg p = true) (t : Nat) :
    0 ≤ evalPoly p (t : Int) := by sorry
