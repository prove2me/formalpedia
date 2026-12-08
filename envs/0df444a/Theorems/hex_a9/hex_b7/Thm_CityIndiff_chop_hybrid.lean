-- Prove2me | Theorems.hex_a9.hex_b7.Thm_CityIndiff_chop_hybrid
-- name    : CityIndiff.chop_hybrid
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:51.655253+00:00
-- url     : https://prove2.me/theorems/a9b78079-72a3-55ea-bd23-42108e95a706
-- title:
--   The chop-MD simulator is perfect in the hybrid world
-- statement:
--   For finite $Z,T,B,M$, every $iv\in Z\times T$, every padding $\mathrm{pad}:M\to B^*$ and every distinguisher $D$,
--   $$\Pr_f\big[D^{\mathrm{chopMD}^f,\,f}=1\big]=\Pr_{F,\rho}\big[D^{\mathrm{chopMD}^{S^F},\,S^F}=1\big]$$
--   with $S=$ `chopSim iv pad`.
-- source:
--   J.-S. Coron, Y. Dodis, C. Malinaud, P. Puniya, Merkle-Damgård revisited: how to construct a hash function, CRYPTO 2005, https://cs.nyu.edu/~dodis/ps/merkle.pdf (proof of Theorem 3.3, §4)

import Mathlib
import Definitions.hex_36.hex_bf.Def_CityIndiff

open CityIndiff

/-- **The chop-MD simulator is perfect in the hybrid world.** For every padding and every
distinguisher, the real world `(chopMD^f, f)` and the hybrid world
`(chopMD^{S^F}, S^F)` with `S = chopSim iv pad` give exactly the same output probability. -/
theorem CityIndiff.chop_hybrid {Z T B M : Type} [Fintype Z] [DecidableEq Z] [Fintype T]
    [DecidableEq T] [Fintype B] [DecidableEq B] [Fintype M] [DecidableEq M]
    (iv : Z × T) (pad : M → List B) (D : Dist ((Z × T) × B) (Z × T) M Z) :
    prob (fun f : (Z × T) × B → Z × T => realOut (chopC iv pad) D f = true) =
      prob (fun p : (M → Z) × (chopSim iv pad).Ω =>
        hybOut (chopC iv pad) (chopSim iv pad) D p.1 p.2 = true) := by sorry
