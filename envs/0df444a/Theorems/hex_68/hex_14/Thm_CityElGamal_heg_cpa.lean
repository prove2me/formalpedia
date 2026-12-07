-- Prove2me | Theorems.hex_68.hex_14.Thm_CityElGamal_heg_cpa
-- name    : CityElGamal.heg_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:05:48.057627+00:00
-- url     : https://prove2.me/theorems/6814271d-8f0c-51aa-b7e7-f9cfadb3ca4c
-- title:
--   Hashed ElGamal is IND-CPA from CDH in the random-oracle model
-- statement:
--   Let $M$ be a finite additive group. Hashed ElGamal encrypts $m\in M$ under $pk=g^x$ as $(g^r, h(pk^r)+m)$ with $h:G\to M$ a random oracle (a uniform function). For every adaptive IND-CPA adversary $A$ with oracle access to $h$ (at most $q_H$ hash queries are answered; later ones get $0$),
--   $$\mathrm{Adv}^{\mathrm{cpa}}_{\mathrm{HEG}}(A) \le 2\,q_H\cdot\mathrm{Adv}^{\mathrm{cdh}}_g(\mathsf{hegRed}(A)),$$
--   where the fixed reduction on $(X,Y)$ runs $A$ with $pk=X$, answers hash queries with its own uniform $h$, answers the challenge with $(Y,c)$ for a uniform $c\in M$, and outputs the $i$-th logged hash query for a uniform $i<q_H$ (or $1$ if there is none). The factor $2$ is not tight (the bad event has the same probability in both worlds), and the default output only weakens the bound. No assumption on $g$ is needed.
-- source:
--   D. Boneh and V. Shoup, A Graduate Course in Applied Cryptography, Chapter 11 (hashed ElGamal / ElGamal in the random-oracle model from CDH; one-time CCA-secure DEMs and KEM/DEM hybrid encryption), https://toc.cryptobook.us

import Mathlib
import Definitions.hex_9c.hex_9a.Def_CityElGamal

namespace CityElGamal

/-- Hashed ElGamal is IND-CPA in the random-oracle model under CDH: for every adversary
`A` making at most `qH` answered hash queries,
`Adv^cpa(A) ≤ 2 · qH · Adv^cdh(hegRed A)`, where the fixed reduction outputs a uniformly
chosen logged hash query. -/
theorem heg_cpa {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G)
    (M : Type) [AddCommGroup M] [Fintype M] [DecidableEq M] (qH : ℕ)
    (A : OAdv G (HQ G M) (HR G M) Bool) :
    advHEG M g qH A ≤ 2 * qH * advCDH g (hegRed M qH A) := by sorry

end CityElGamal
