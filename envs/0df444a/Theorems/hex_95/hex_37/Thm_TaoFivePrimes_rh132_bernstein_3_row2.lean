-- Prove2me | Theorems.hex_95.hex_37.Thm_TaoFivePrimes_rh132_bernstein_3_row2
-- name    : TaoFivePrimes.rh132_bernstein_3_row2
-- status  : Proved
-- author  : @Johan Mercedes
-- created : 2026-10-28T00:38:28.993225+00:00
-- url     : https://prove2.me/theorems/953701af-dceb-4e99-a80d-cf5855031cc2
-- title:
--   Bernstein Row2 arithmetic for heights 134.4–135
-- statement:
--   For rows $i\in[6,8]$ and all 23 columns, the stored matrix R agrees exactly with the corresponding finite Bernstein change of basis. This is a finite rational identity for the candidate polynomial data.
-- source:
--   Exact rational Bernstein framework adapted from sometik179; the candidate xi polynomial uses the theta/Mellin framework due to Gabewhigham.

import Definitions.hex_73.hex_c4.Def_TaoFivePrimes_RH132BernsteinImag134p4To135
import Mathlib

theorem TaoFivePrimes.rh132_bernstein_3_row2 : ∀ i : Fin 3, ∀ j : Fin 23,
    RH132BernsteinImag134p4To135.r ⟨6+i.val, by omega⟩ j = RH132BernsteinImag134p4To135.transform 22 (RH132BernsteinImag134p4To135.a ⟨6+i.val, by omega⟩) j := by sorry
