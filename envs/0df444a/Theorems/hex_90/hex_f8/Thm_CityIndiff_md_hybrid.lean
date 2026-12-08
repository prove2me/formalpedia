-- Prove2me | Theorems.hex_90.hex_f8.Thm_CityIndiff_md_hybrid
-- name    : CityIndiff.md_hybrid
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:51.958957+00:00
-- url     : https://prove2.me/theorems/90f83537-37cb-5811-8e2e-19b41c5f3570
-- title:
--   The MD simulator is perfect in the hybrid world
-- statement:
--   For finite $S,B,M$, every $iv\in S$, every padding $\mathrm{pad}:M\to B^*$ and every distinguisher $D$,
--   $$\Pr_f\big[D^{\mathrm{MD}^f,\,f}=1\big]=\Pr_{F,\rho}\big[D^{\mathrm{MD}^{S^F},\,S^F}=1\big]$$
--   with $S=$ `mdSim iv pad`: routing the construction through the simulator gives exactly the real world.
-- source:
--   J.-S. Coron, Y. Dodis, C. Malinaud, P. Puniya, Merkle-Damgård revisited: how to construct a hash function, CRYPTO 2005, https://cs.nyu.edu/~dodis/ps/merkle.pdf (proof of Theorem 3.1, §4: the simulator answers consistently with the real world when the construction is routed through it)

import Mathlib
import Definitions.hex_36.hex_bf.Def_CityIndiff

open CityIndiff

/-- **The prefix-free MD simulator is perfect in the hybrid world.** For every padding and
every distinguisher, the real world `(MD^f, f)` and the hybrid world `(MD^{S^F}, S^F)` with
`S = mdSim iv pad` give exactly the same output probability. -/
theorem CityIndiff.md_hybrid {S B M : Type} [Fintype S] [DecidableEq S] [Fintype B]
    [DecidableEq B] [Fintype M] [DecidableEq M] (iv : S) (pad : M → List B)
    (D : Dist (S × B) S M S) :
    prob (fun f : S × B → S => realOut (mdC iv pad) D f = true) =
      prob (fun p : (M → S) × (mdSim iv pad).Ω =>
        hybOut (mdC iv pad) (mdSim iv pad) D p.1 p.2 = true) := by sorry
