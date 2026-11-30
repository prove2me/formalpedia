-- Prove2me | Theorems.hex_63.hex_de.Thm_OpenProblems_QEDE231_claim
-- name    : OpenProblems.QEDE231.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T08:05:03.081761+00:00
-- url     : https://prove2.me/theorems/63debf09-06e8-548a-aab4-0a50f885ecdc
-- title:
--   AKLT spectral gap on hat tilings
-- statement:
--   For a hat tiling $\mathcal T$ let $G_{\mathcal T}$ be its planar graph: vertices are points lying in at least three tiles, edges are the boundary arcs between consecutive such points. Put spin $S_v=\deg(v)/2$ at each $v$ and, for finite $\Lambda$, $H_\Lambda=\sum_{uv\in E(\Lambda)}P^{(S_u+S_v)}_{uv}$ (projection onto total spin $S_u+S_v$). Prove there is $\gamma>0$ such that for every hat tiling $\mathcal T$ the infinite-volume AKLT model on $G_{\mathcal T}$ has a unique frustration-free ground state $\omega$, and its GNS Hamiltonian $H_\omega$ has $\ker H_\omega=\mathbb C\Omega_\omega$ and $\operatorname{spec}(H_\omega)\setminus\{0\}\subseteq[\gamma,\infty)$.
-- source:
--   QED open problem QED-E231, https://floration.github.io/QED/#QED-E231

import Mathlib
import Definitions.hex_de.hex_38.Def_QED_E231

namespace OpenProblems.QEDE231
theorem claim : Claim := by sorry
end OpenProblems.QEDE231
