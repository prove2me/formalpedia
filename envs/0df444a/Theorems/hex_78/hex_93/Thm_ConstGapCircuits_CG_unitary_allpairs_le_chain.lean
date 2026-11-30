-- Prove2me | Theorems.hex_78.hex_93.Thm_ConstGapCircuits_CG_unitary_allpairs_le_chain
-- name    : ConstGapCircuits.CG.unitary_allpairs_le_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:27:47.482146+00:00
-- url     : https://prove2.me/theorems/78938f03-d72d-56af-85ed-b57803aa8c01
-- title:
--   All-pairs average is dominated by the chain average (unitary case)
-- statement:
--   Let $n\ge2$ and $\rho$ a continuous unitary representation of $\mathrm{SU}(2^n)$, and write $\mathrm{LU}_{a,b}=\mathrm{LU}(\{a,b\},n)$, $\Pi=\Pi(\rho|\mathrm{SU}(2^n))$. Then
--
--   $$\Big\|\frac{2}{n(n-1)}\sum_{i<j}\Pi(\rho|\mathrm{LU}_{i,j})-\Pi\Big\|\le\Big\|\frac1{n-1}\sum_{j=1}^{n-1}\Pi(\rho|\mathrm{LU}_{j,j+1})-\Pi\Big\|.$$
--
--   This is the implication (4.2) $\Rightarrow$ (4.3) in the proof of Theorem 4.1 of the source, by the same qubit-permutation averaging argument as eq. (2.10).
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Theorem 4.1 (proof of (4.3)) and eq. (2.10)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.unitary_allpairs_le_chain (n : ℕ) (hn : 2 ≤ n) (ρ : UnitaryRep (SU n)) :
    opNorm (allPairsProjector n localUnitary ρ - invariantProjector ρ) ≤
      opNorm (chainProjector n localUnitary ρ - invariantProjector ρ) := by sorry

end ConstGapCircuits
