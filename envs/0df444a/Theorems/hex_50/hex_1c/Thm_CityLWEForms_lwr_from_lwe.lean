-- Prove2me | Theorems.hex_50.hex_1c.Thm_CityLWEForms_lwr_from_lwe
-- name    : CityLWEForms.lwr_from_lwe
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:50.205871+00:00
-- url     : https://prove2.me/theorems/501ca074-2bfe-5794-80da-7281beca6e92
-- title:
--   Learning with rounding from LWE with bounded error (concrete bound)
-- statement:
--   Throughout, $q\ge1$ is a modulus, an **instance** is a pair $(A,b)\in\mathbb Z_q^{m\times n}\times\mathbb Z_q^m$, a distribution is the image of uniform coins from a nonempty finite set, and $\mathrm{Adv}^{\mathrm{lwe}}_{m,\sigma,\chi}(D)$ is the absolute difference between the acceptance probabilities of a distinguisher $D$ (an arbitrary function of finite uniform coins and an instance) on $(A,As+e)$, with $A$ uniform, $s\leftarrow\sigma$, $e\leftarrow\chi^m$, and on a uniform pair $(A,u)$.
--
--   Let $p\mid q$ and let $\lfloor x\rfloor_p=\lfloor x/(q/p)\rfloor\in\mathbb Z_p$ be floor rounding (on the representative of $x$ in $[0,q)$), applied coordinatewise. The **LWR advantage** $\mathrm{Adv}^{\mathrm{lwr}}_{\sigma,p}(D)$ is the advantage of $D$ between $(A,\lfloor As\rfloor_p)$, with $A$ uniform and $s\leftarrow\sigma$, and $(A,\lfloor u\rfloor_p)$ with $(A,u)$ uniform. An element $x\in\mathbb Z_q$ is a **border point** if $\lfloor x+d\rfloor_p\ne\lfloor x\rfloor_p$ for some $d\in\mathbb Z_q$ whose centred representative has absolute value at most $B$. Two fixed LWE distinguishers are used: $\mathsf{roundRed}_pD$ rounds the challenge and runs $D$; $\mathsf{borderRed}_{p,B}$ has no coins and accepts $(A,b)$ iff some coordinate of $b$ is a border point.
--
--   Suppose every value in the support of $\chi$ has centred representative of absolute value at most $B$. Then for every secret distribution $\sigma$ and every LWR distinguisher $D$,
--
--   $$
--   \mathrm{Adv}^{\mathrm{lwr}}_{\sigma,p}(D)\le\mathrm{Adv}^{\mathrm{lwe}}_{m,\sigma,\chi}(\mathsf{roundRed}_pD)+\mathrm{Adv}^{\mathrm{lwe}}_{m,\sigma,\chi}(\mathsf{borderRed}_{p,B})+\frac{2mBp}{q}.
--   $$
--
--   This is a concrete form of the reduction from LWE to learning with rounding: the last term is the probability that a uniform vector has a coordinate within $B$ of a rounding boundary, and the second term pays for transferring that event from the uniform world to the LWE world.
--
--   **Formalization Note** Absolute values on $\mathbb Z_q$ are those of `ZMod.valMinAbs`. Compared with the source, rounding is floor rounding and $p\mid q$ is assumed.
-- source:
--   cf. A. Banerjee, C. Peikert, A. Rosen, Pseudorandom functions and lattices, EUROCRYPT 2012, https://eprint.iacr.org/2011/401 — the reduction from LWE to LWR, concrete version (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_78.hex_c8.Def_CityLWEForms

open Matrix

namespace CityLWEForms

/-- Learning with rounding from LWE (cf. BPR12), concrete version. Let `p ∣ q` and
let the error distribution `χ` be supported in `[-B, B]`. For every secret distribution `σ`
and every LWR distinguisher `D`, with the fixed reductions `roundRed p D` (round the
challenge, run `D`) and `borderRed p B` (test whether a coordinate is within `B` of a rounding
boundary),
`advLWR(D) ≤ advLWE(roundRed p D) + advLWE(borderRed p B) + m · 2B · p / q`. -/
theorem lwr_from_lwe {q n m p B : ℕ} [NeZero q] {C : Type} [Fintype C] (hp : p ∣ q)
    (σ : Dist (Fin n → ZMod q)) (χ : Dist (ZMod q))
    (hB : ∀ ω, (χ.draw ω).valMinAbs.natAbs ≤ B) (D : C → LInst q p n m → Bool) :
    advLWR σ p D ≤
      advLWE σ χ (roundRed p D) + advLWE σ χ (borderRed (n := n) (m := m) p B) +
        (m : ℝ) * (2 * B) * p / q := by sorry

end CityLWEForms
