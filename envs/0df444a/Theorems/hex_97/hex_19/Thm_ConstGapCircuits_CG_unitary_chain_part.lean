-- Prove2me | Theorems.hex_97.hex_19.Thm_ConstGapCircuits_CG_unitary_chain_part
-- name    : ConstGapCircuits.CG.unitary_chain_part
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:24:58.135915+00:00
-- url     : https://prove2.me/theorems/971983a8-c5bd-4239-befa-89760cc4bce6
-- title:
--   Chain average of two-qubit local unitary projectors, eq. (4.2)
-- statement:
--   Let $n\ge2$ and let $\rho$ be a continuous unitary representation of $\mathrm{SU}(2^n)$. With $\mathrm{LU}_{j,j+1}=\mathrm{LU}(\{j,j+1\},n)$,
--
--   $$\Big\|\frac{1}{n-1}\sum_{j=1}^{n-1}\Pi(\rho|\mathrm{LU}_{j,j+1})-\Pi(\rho|\mathrm{SU}(2^n))\Big\|\le1-\frac{1}{9\cdot2^{45}(n-1)}.$$
--
--   This is inequality (4.2) of Theorem 4.1 of the source (stated there for nontrivial irreducible $\rho$; subtracting the invariant projector makes it valid for every $\rho$).
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Theorem 4.1, eq. (4.2)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.unitary_chain_part (n : ℕ) (hn : 2 ≤ n) (ρ : UnitaryRep (SU n)) :
    opNorm (chainProjector n localUnitary ρ - invariantProjector ρ) ≤
      1 - 1 / (9 * (2 : ℝ)^45 * ((n - 1 : ℕ) : ℝ)) := by sorry

end ConstGapCircuits
