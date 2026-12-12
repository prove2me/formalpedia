-- Prove2me | Theorems.hex_cd.hex_18.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_mobius_mul_prime_sq
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.mobius_mul_prime_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:52:56.439011+00:00
-- url     : https://prove2.me/theorems/cd183ea1-9c9c-5b2b-85af-c9beba64dbb2
-- title:
--   Mobius mul prime sq (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.mobius_mul_prime_sq` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L2016-L2074

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.mobius_mul_prime_sq {p m : Nat} (hp : IsPrime p) :
    mobius (p * (p * m)) = 0 := by sorry
