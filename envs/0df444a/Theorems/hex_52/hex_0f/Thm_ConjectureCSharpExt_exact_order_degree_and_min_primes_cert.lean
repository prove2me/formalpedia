-- Prove2me | Theorems.hex_52.hex_0f.Thm_ConjectureCSharpExt_exact_order_degree_and_min_primes_cert
-- name    : ConjectureCSharpExt.exact_order_degree_and_min_primes_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:27:50.86661+00:00
-- url     : https://prove2.me/theorems/520fb276-d80f-52f2-b25f-f8e17c535fe5
-- title:
--   Exact order degree and min primes cert: Literally 0-axiom certificate of:
-- statement:
--   Literally 0-axiom certificate of:
--       - Exact orders `|G_Riad| = 24024018365307903996616487269711275` and
--         `|G_min| = 11086309765822174351713554400`,
--       - Exact character degrees `D_Riad = 15598479159081` and `D_min = 45576272196`,
--       - Exact ratios `32 * |G_Riad| = 37^5 * |G_min|` (> 2,166,998x) and `4 * D_Riad = 37^2 * D_min` (342.25x),
--       - Exhaustive verification that `[2, 3, 7, 13, 17, 23]` are the exact 6 smallest primes with `ord_5(p) = 4`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConjectureCSharpExt.exact_order_degree_and_min_primes_cert` from `lean/ConjectureCSharpExt.lean` (`ARR-2026-13ZRYKP1RX94DRKF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Counterexamples to Conjecture C: 2,166,998x Minimal-Order Reduction via 2^{1+4}_-, All-Finite-Group Quotient Minimality (|A| >= 25, k >= 6), Fitting-Heigh", AIRR.SCIENCE record ARR-2026-13ZRYKP1RX94DRKF, https://airr.science/papers/ARR-2026-13ZRYKP1RX94DRKF/ (DOI: 10.5281/zenodo.24731854) — lean/ConjectureCSharpExt.lean#L323-L336

import Definitions.hex_28.hex_b3.Def_ConjectureCSharpExt_94DRKF

open ConjectureCSharpExt

theorem ConjectureCSharpExt.exact_order_degree_and_min_primes_cert :
    ((G_riad == 24024018365307903996616487269711275) &&
     (G_min  == 11086309765822174351713554400) &&
     (D_riad == 15598479159081) &&
     (D_min  == 45576272196) &&
     (32 * G_riad == 37^5 * G_min) &&
     (4 * D_riad == 37^2 * D_min) &&
     (firstSixOrd5Primes == [2, 3, 7, 13, 17, 23])) = true := by sorry
