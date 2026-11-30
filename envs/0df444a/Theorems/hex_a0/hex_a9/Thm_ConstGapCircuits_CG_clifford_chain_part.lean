-- Prove2me | Theorems.hex_a0.hex_a9.Thm_ConstGapCircuits_CG_clifford_chain_part
-- name    : ConstGapCircuits.CG.clifford_chain_part
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:24:33.626123+00:00
-- url     : https://prove2.me/theorems/a0a98e9c-5c28-539e-9a27-9cc8a8d66ae5
-- title:
--   Chain average of local Clifford projectors, eq. (2.8)
-- statement:
--   Let $n\ge2$ and let $\rho$ be a continuous unitary representation of the Clifford group $\mathrm{Cl}(n)$. With $\mathrm{Cl}_{j,j+1}=\mathrm{LCl}(\{j,j+1\},n)$,
--
--   $$\Big\|\frac{1}{n-1}\sum_{j=1}^{n-1}\Pi(\rho|\mathrm{Cl}_{j,j+1})-\Pi(\rho|\mathrm{Cl}(n))\Big\|\le1-\frac{1}{5(n-1)}.$$
--
--   This is the first inequality (2.8) of Theorem 2.7 of the source, proved by Knabe's method from the three-qubit local gap of Corollary 2.5.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Theorem 2.7, eq. (2.8)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.clifford_chain_part (n : ℕ) (hn : 2 ≤ n) (ρ : UnitaryRep (Cl n)) :
    opNorm (chainProjector n localClifford ρ - invariantProjector ρ) ≤
      1 - 1 / (5 * ((n - 1 : ℕ) : ℝ)) := by sorry

end ConstGapCircuits
