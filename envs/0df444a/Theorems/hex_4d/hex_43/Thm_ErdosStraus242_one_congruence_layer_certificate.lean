-- Prove2me | Theorems.hex_4d.hex_43.Thm_ErdosStraus242_one_congruence_layer_certificate
-- name    : ErdosStraus242.one_congruence_layer_certificate
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T12:54:22.367197+00:00
-- url     : https://prove2.me/theorems/4d43007f-27f0-546f-b5ec-264da17d9b07
-- title:
--   One congruence gives three distinct Erdős–Straus denominators
-- statement:
--   Let n+r=4x, 2<r<n and gcd(r,nx)=1. If de=(nx)², testing r | nx+d alone suffices to produce three positive distinct unit denominators for 4/n.
-- source:
--   Erdős Problem 242, auxiliary to https://prove2.me/theorems/f7e287e3-3713-433d-9c0a-049b8fefb2fb and the fixed-denominator criterion https://prove2.me/theorems/5abccfda-7af2-57a8-ae04-d4ce7a5c8512.

import Mathlib
import Definitions.hex_c0.hex_0a.Def_ErdosStraus242

theorem ErdosStraus242.one_congruence_layer_certificate (n x r d e : ℕ) (hr : 2 < r) (hn : r < n) (hx : 0 < x)
    (hl : n+r=4*x) (hc : r.Coprime (n*x)) (hm : d*e=(n*x)^2)
    (ht : r ∣ n*x+d) :
    ErdosStraus242.IsErdosStraus n := by sorry
