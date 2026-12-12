-- Prove2me | Theorems.hex_61.hex_e4.Thm_CartanKillingClosureChevalleyRicci_thm16_F4_length_and_chevalley_roots
-- name    : CartanKillingClosureChevalleyRicci.thm16_F4_length_and_chevalley_roots
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:02:05.611861+00:00
-- url     : https://prove2.me/theorems/61e498ba-b427-5547-adbf-4cbf5cb22c1a
-- title:
--   Thm16 F4 length and chevalley roots: Theorem 16: Exact algebraic discriminants and root localizations for weighted F_4
-- statement:
--   Theorem 16: Exact algebraic discriminants and root localizations for weighted F_4
--       (root-length gamma = 2 and canonical Chevalley N^2 in {1, 4}), certifying all three
--       exact radicands and the witness P_{F_4^Chev}(-1) = +1007 > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm16_F4_length_and_chevalley_roots` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L417-L430

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm16_F4_length_and_chevalley_roots :
    -- Exact reduced discriminant of 620160 x^2 - 5870056 x + 8964993 = 0:
    ((733757 : Int) * 733757 - 38760 * 8964993 = 190916206369) ∧
    -- Exact discriminant of 156240 x^2 - 1057791 x - 1213024 = 0:
    ((1057791 : Int) * 1057791 + 4 * 156240 * 1213024 = 1877013278721) ∧
    (let pLen (a b : Int) := 620160 * a * a - 5870056 * a * b + 8964993 * b * b
     let pChev (a b : Int) := 156240 * a * a - 1057791 * a * b - 1213024 * b * b
     pLen 1914456 1000000 > 0 ∧ pLen 1914457 1000000 < 0 ∧
     pChev (-1) 1 = 1007 ∧
     pChev (-999266) 1000000 > 0 ∧ pChev (-999265) 1000000 < 0) := by sorry
