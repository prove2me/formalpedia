-- Prove2me | Theorems.hex_67.hex_30.Thm_Airr_8DCR4W_DerandSunflowerSharp_odd_krawtchouk_dual_lp_expectation
-- name    : Airr_8DCR4W.DerandSunflowerSharp.odd_krawtchouk_dual_lp_expectation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:00:38.023625+00:00
-- url     : https://prove2.me/theorems/67307834-ddb0-577a-a726-7e99e773585b
-- title:
--   Odd krawtchouk dual lp expectation: **Universal Odd-`(2k+1)` Biased Krawtchouk Dual-LP Expectation Identity:**
-- statement:
--   **Universal Odd-`(2k+1)` Biased Krawtchouk Dual-LP Expectation Identity:**
--       For ALL `a, b, m, k : Nat`:
--       `muSum a b (m + 1) (oddKrawCert a b k) = b * (a + b)^m * b^k * biasedSum a b m k`.
--       Dividing by `(a + b)^(m + 1) * b^(2k)` gives `E_{mu_q}[Q_{2k+1}] = (1 - q) * M_k(m, q)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8DCR4W.DerandSunflowerSharp.odd_krawtchouk_dual_lp_expectation` from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L1072-L1086

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.odd_krawtchouk_dual_lp_expectation (a b m k : Nat) :
    muSum (a : Int) (b : Int) (m + 1) (oddKrawCert (a : Int) (b : Int) k) =
      (b : Int) * (((a + b : Nat) : Int) ^ m * (b : Int) ^ k * (biasedSum a b m k : Int)) := by sorry
