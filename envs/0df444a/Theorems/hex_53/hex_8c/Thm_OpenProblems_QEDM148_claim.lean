-- Prove2me | Theorems.hex_53.hex_8c.Thm_OpenProblems_QEDM148_claim
-- name    : OpenProblems.QEDM148.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:56:42.469975+00:00
-- url     : https://prove2.me/theorems/538ce9cc-b27e-483b-a1a0-e7f8985bd998
-- title:
--   Critical Ising interfaces on the hat tiling converge to SLE(3)
-- statement:
--   Let $G_T$ be the tile-adjacency graph of a hat tiling $T$ (Smith–Myers–Kaplan–Goodman-Strauss hat, reflections allowed; tiles adjacent iff they share a boundary segment of positive length), with the ferromagnetic nearest-neighbour Ising model, $J\equiv1$. Prove: (i) there is $\beta_c\in(0,\infty)$, independent of $T$, such that the plus-state magnetisation of every tile vanishes for $0<\beta\le\beta_c$ and is positive for $\beta>\beta_c$; (ii) for every hat tiling $T$, every Jordan domain $\Omega$ with distinct boundary points $a,b$, and all discretisations $(\Omega_\delta,a_\delta,b_\delta)$ by simply connected unions of tiles of $\delta T$ whose boundary curves converge to $\partial\Omega$ uniformly up to reparametrisation, with $a_\delta\to a$, $b_\delta\to b$: with Dobrushin boundary conditions ($+$ on the boundary arc from $a_\delta$ to $b_\delta$, $-$ on the other) at $\beta=\beta_c$, the interface from $a_\delta$ to $b_\delta$ (any interface path, whatever choice is made at vertices where several interface edges meet) converges in law, in the topology of curves up to reparametrisation, to chordal $\mathrm{SLE}_3$ in $(\Omega,a,b)$. Shared milestone: part (i), a common $\beta_c$ for all hat tilings, is also the first step of QED-E096; it can be credited separately.
-- source:
--   QED open problem QED-M148, https://floration.github.io/QED/#QED-M148

import Mathlib
import Definitions.hex_8f.hex_4e.Def_QED_M148

namespace OpenProblems.QEDM148
theorem claim : Claim := by sorry
end OpenProblems.QEDM148
