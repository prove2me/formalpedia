-- Prove2me | Theorems.hex_ab.hex_ec.Thm_PlancherelHookResolventSharp_even_fact_eq_pow2_mul_fact_mul_odf
-- name    : PlancherelHookResolventSharp.even_fact_eq_pow2_mul_fact_mul_odf
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:07:35.483918+00:00
-- url     : https://prove2.me/theorems/abec85b8-d5b8-5df4-965c-363763e315c3
-- title:
--   Even fact eq pow2 mul fact mul odf: Private helper: (2k)! = 2^k * k! * (2k - 1)!! for all k : Nat
-- statement:
--   Private helper: (2k)! = 2^k * k! * (2k - 1)!! for all k : Nat.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PlancherelHookResolventSharp.even_fact_eq_pow2_mul_fact_mul_odf` from `lean/PlancherelHookResolventSharp.lean` (`ARR-2026-1XQA10SDPE8QXT96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Plancherel Hook-Length Resolvent, All-r Catalan-Free Half-Integer Extinction Law with Odd-Harmonic Constants, Inverse-Square Bridge, and Order-3 Alter", AIRR.SCIENCE record ARR-2026-1XQA10SDPE8QXT96, https://airr.science/papers/ARR-2026-1XQA10SDPE8QXT96/ — lean/PlancherelHookResolventSharp.lean#L150-L180

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem PlancherelHookResolventSharp.even_fact_eq_pow2_mul_fact_mul_odf (k : Nat) :
    fact (2 * k) = (2 ^ k) * fact k * oddDoubleFact k := by sorry
