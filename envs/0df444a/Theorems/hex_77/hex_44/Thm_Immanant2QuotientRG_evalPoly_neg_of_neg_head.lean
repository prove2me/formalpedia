-- Prove2me | Theorems.hex_77.hex_44.Thm_Immanant2QuotientRG_evalPoly_neg_of_neg_head
-- name    : Immanant2QuotientRG.evalPoly_neg_of_neg_head
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:09:13.618354+00:00
-- url     : https://prove2.me/theorems/7744e1db-9d36-51bd-9b57-26fe3ae7db53
-- title:
--   Eval Poly neg of neg head: Theorem 7 (UNIVERSAL STRICT NEGATIVITY OVER ALL Nat):
-- statement:
--   Theorem 7 (UNIVERSAL STRICT NEGATIVITY OVER ALL Nat):
--       If c < 0 and allNonpos cs = true, then evalPoly (c :: cs) t < 0 for every t : Nat.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant2QuotientRG.evalPoly_neg_of_neg_head` from `src/Immanant2QuotientRG.lean` (`ARR-2026-7ZD86H248892ZVHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean#L211-L240

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem Immanant2QuotientRG.evalPoly_neg_of_neg_head (c : Int) (cs : List Int) (hc : c < 0)
    (hcs : allNonpos cs = true) (t : Nat) :
    evalPoly (c :: cs) (t : Int) < 0 := by sorry
