-- Prove2me | Theorems.hex_c5.hex_b0.Thm_Immanant2QuotientRG_evalPoly_shift
-- name    : Immanant2QuotientRG.evalPoly_shift
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:09:31.207523+00:00
-- url     : https://prove2.me/theorems/c5b0252a-857f-53cc-a092-7313e86c488f
-- title:
--   Eval Poly shift (ARR-2026-7ZD86H248892ZVHX)
-- statement:
--   Formalized theorem `Immanant2QuotientRG.evalPoly_shift` from **2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Immanant Matching Polynomials** (`ARR-2026-7ZD86H248892ZVHX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Immanant2QuotientRG.lean` (`ARR-2026-7ZD86H248892ZVHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean#L167-L171

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem Immanant2QuotientRG.evalPoly_shift (p : List Int) (s0 t : Int) :
    evalPoly (polyShift p s0) t = evalPoly p (s0 + t) := by sorry
