-- Prove2me | Theorems.hex_9a.hex_a1.Thm_CityKEX_dbl_recon_correct
-- name    : CityKEX.dbl_recon_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:38:13.449786+00:00
-- url     : https://prove2.me/theorems/9aa1abda-36ff-5205-bca1-839ea7caaa9f
-- title:
--   Correctness of reconciliation after randomised doubling
-- statement:
--   Let $q\ge1$, $v,w\in\mathbb{Z}_q$ with $8\,|w-v|+4<q$, where $|\cdot|$ is the absolute value of the representative in $(-q/2,q/2]$. For all coins of $\mathrm{dbl}$, with $\bar v=\mathrm{dbl}(v)\in\mathbb{Z}_{2q}$, $$\mathrm{rec}\bigl(2w,\langle\bar v\rangle_2\bigr)=\lfloor\bar v\rceil_2\quad\text{in }\mathbb{Z}_{2q},$$ where $2w$ is the deterministic doubling (`dbl0 w`) and rec, rounding and cross-rounding are taken modulo $2q$.
-- source:
--   cf. C. Peikert, Lattice cryptography for the Internet, PQCrypto 2014, https://eprint.iacr.org/2014/070 — correctness of reconciliation for odd modulus via the randomised doubling (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_dc.hex_53.Def_CityKEX

namespace CityKEX

open Matrix

/-- Correctness of reconciliation after randomised doubling (cf. Peikert 2014): if
`8·|w - v| + 4 < q` and `v̄ = dbl(v)`, then `rec(2w, ⟨v̄⟩₂) = ⌊v̄⌉₂` in `ℤ_{2q}`, for all coins
of `dbl`. -/
theorem dbl_recon_correct {q : ℕ} [NeZero q] (v w : ZMod q) (c : Bool × Bool)
    (h : 8 * absZ (w - v) + 4 < q) :
    recon (dbl0 w) (cross (dbl v c)) = rnd (dbl v c) := by sorry

end CityKEX
