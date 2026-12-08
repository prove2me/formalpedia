-- Prove2me | Theorems.hex_b0.hex_86.Thm_CityKEX_dbl_round_uniform_given_cross
-- name    : CityKEX.dbl_round_uniform_given_cross
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:38:11.731504+00:00
-- url     : https://prove2.me/theorems/b0862b65-b48d-5a5e-a0c3-70a981ce9099
-- title:
--   After randomised doubling, rounding is uniform given the cross-rounding (every modulus)
-- statement:
--   Let $q\ge1$, $v$ uniform in $\mathbb{Z}_q$, and $\bar v=\mathrm{dbl}(v)\in\mathbb{Z}_{2q}$ with independent uniform coins. With rounding and cross-rounding taken modulo $2q$, for all bits $b,h$ $$\Pr\bigl[\lfloor\bar v\rceil_2=b\ \wedge\ \langle\bar v\rangle_2=h\bigr]=\tfrac12\Pr\bigl[\langle\bar v\rangle_2=h\bigr].$$
-- source:
--   cf. C. Peikert, Lattice cryptography for the Internet, PQCrypto 2014, https://eprint.iacr.org/2014/070 — uniformity of the rounding of dbl(v) given its cross-rounding, for arbitrary modulus (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_dc.hex_53.Def_CityKEX

namespace CityKEX

open Matrix

/-- Rounding after randomised doubling is uniform given the cross-rounding, for every
modulus `q ≥ 1` (cf. Peikert 2014): for uniform `v ∈ ℤ_q` and `v̄ = dbl(v) ∈ ℤ_{2q}`,
`Pr[⌊v̄⌉₂ = b ∧ ⟨v̄⟩₂ = h] = (1/2)·Pr[⟨v̄⟩₂ = h]`. -/
theorem dbl_round_uniform_given_cross {q : ℕ} [NeZero q] (b h : Bool) :
    prob (fun x : ZMod q × (Bool × Bool) => rnd (dbl x.1 x.2) = b ∧ cross (dbl x.1 x.2) = h) =
      (1 / 2) * prob (fun x : ZMod q × (Bool × Bool) => cross (dbl x.1 x.2) = h) := by sorry

end CityKEX
