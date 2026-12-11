-- Prove2me | Theorems.hex_71.hex_49.Thm_Airr_8DCR4W_DerandSunflowerSharp_eKraw_muSum_orthogonality
-- name    : Airr_8DCR4W.DerandSunflowerSharp.eKraw_muSum_orthogonality
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:59:14.308851+00:00
-- url     : https://prove2.me/theorems/7149083d-54fc-5784-82c4-b3e851b2cbab
-- title:
--   E Kraw mu Sum orthogonality: **Universal Biased Krawtchouk Orthogonality under `muSum` (all `a, b : Int`, all `m, j1, j2 : Nat`):**
-- statement:
--   **Universal Biased Krawtchouk Orthogonality under `muSum` (all `a, b : Int`, all `m, j1, j2 : Nat`):**
--       `muSum a b m (fun xs => eKraw a b j1 xs * eKraw a b j2 xs) =`
--       `(if j1 = j2 then (a + b)^m * (binom m j1 : Int) * (a * b)^j1 else 0)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8DCR4W.DerandSunflowerSharp.eKraw_muSum_orthogonality` from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L716-L895

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.eKraw_muSum_orthogonality (a b : Int) :
    ∀ (m j1 j2 : Nat),
      muSum a b m (fun xs => eKraw a b j1 xs * eKraw a b j2 xs) =
      if j1 = j2 then (a + b) ^ m * (binom m j1 : Int) * (a * b) ^ j1 else 0 := by sorry
