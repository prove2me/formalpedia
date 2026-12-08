-- Prove2me | Theorems.hex_a9.hex_8e.Thm_CityKEX_recon_correct
-- name    : CityKEX.recon_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:38:08.759573+00:00
-- url     : https://prove2.me/theorems/a98edc1f-997b-5840-a4a7-eef1e6b68193
-- title:
--   Correctness of reconciliation: $\mathrm{rec}(v+e,\langle v\rangle_2)=\lfloor v\rceil_2$ for $e\in[-q/8,q/8)$
-- statement:
--   Let $q\ge1$ and $v,e\in\mathbb{Z}_q$, where the representative of $e$ in $(-q/2,q/2]$ lies in $E=[-q/8,q/8)$ (`inE e`). Then $$\mathrm{rec}\bigl(v+e,\langle v\rangle_2\bigr)=\lfloor v\rceil_2,$$ where $\mathrm{rec}(w,b)=0$ if $w\in I_b+E \pmod q$ and $1$ otherwise, with $I_0=\{0,\dots,\lceil q/4\rceil-1\}$ and $I_1=\{-\lfloor q/4\rfloor,\dots,-1\}$. No parity assumption on $q$ is made.
-- source:
--   cf. C. Peikert, Lattice cryptography for the Internet, PQCrypto 2014, https://eprint.iacr.org/2014/070 — correctness of the reconciliation mechanism (stated there for even modulus; here for every modulus) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_dc.hex_53.Def_CityKEX

namespace CityKEX

open Matrix

/-- Correctness of reconciliation (cf. Peikert 2014): if `w = v + e` with
`e ∈ E = [-q/8, q/8)`, then `rec(w, ⟨v⟩₂) = ⌊v⌉₂`. -/
theorem recon_correct {q : ℕ} [NeZero q] (v e : ZMod q) (he : inE e) :
    recon (v + e) (cross v) = rnd v := by sorry

end CityKEX
