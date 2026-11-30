-- Prove2me | Theorems.hex_c4.hex_a9.Thm_OpenProblems_QEDM116_claim
-- name    : OpenProblems.QEDM116.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:55:19.60203+00:00
-- url     : https://prove2.me/theorems/c4a9b6d2-e92d-5e52-a94a-24455722dccd
-- title:
--   Spectral gap of the spin-2 valence-bond-solid (AKLT) model on the square lattice
-- statement:
--   Let $\mathcal H_L=\bigotimes_{x\in(\mathbb Z/L\mathbb Z)^2}\mathbb C^5$, let $\mathbf S_x$ be the spin-2 operators at $x$, and for a nearest-neighbour edge $xy$ of the torus let $P^{(4)}_{xy}$ be the orthogonal projection onto the eigenspace $\{(\mathbf S_x+\mathbf S_y)^2=20\}$ (total spin 4). Let $H_L=\sum_{xy}P^{(4)}_{xy}$, so $H_L\ge0$ and $\ker H_L\neq\{0\}$. Prove there is $\gamma>0$ with $\mathrm{spec}(H_L)\subset\{0\}\cup[\gamma,\infty)$ for all $L\ge3$.
-- source:
--   QED open problem QED-M116, https://floration.github.io/QED/#QED-M116

import Mathlib
import Definitions.hex_9b.hex_f9.Def_QED_M116

namespace OpenProblems.QEDM116
theorem claim : Claim := by sorry
end OpenProblems.QEDM116
