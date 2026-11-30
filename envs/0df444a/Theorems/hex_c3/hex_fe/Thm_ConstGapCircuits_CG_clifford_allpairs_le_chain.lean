-- Prove2me | Theorems.hex_c3.hex_fe.Thm_ConstGapCircuits_CG_clifford_allpairs_le_chain
-- name    : ConstGapCircuits.CG.clifford_allpairs_le_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:27:45.600713+00:00
-- url     : https://prove2.me/theorems/c3feeff6-f723-5a72-ba41-7c1d59c728ee
-- title:
--   All-pairs average is dominated by the chain average (Clifford case)
-- statement:
--   Let $n\ge2$ and $\rho$ a continuous unitary representation of $\mathrm{Cl}(n)$, and write $\mathrm{Cl}_{a,b}=\mathrm{LCl}(\{a,b\},n)$, $\Pi=\Pi(\rho|\mathrm{Cl}(n))$. Then
--
--   $$\Big\|\frac{2}{n(n-1)}\sum_{i<j}\Pi(\rho|\mathrm{Cl}_{i,j})-\Pi\Big\|\le\Big\|\frac1{n-1}\sum_{j=1}^{n-1}\Pi(\rho|\mathrm{Cl}_{j,j+1})-\Pi\Big\|.$$
--
--   This is the implication (2.8) $\Rightarrow$ (2.9) in the proof of Theorem 2.7 of the source: conjugating by qubit-permutation Clifford unitaries $U_\sigma$ maps $\mathrm{Cl}_{i,j}$ to $\mathrm{Cl}_{\sigma(i),\sigma(j)}$, the average over $\sigma\in S_n$ of the conjugated chain average is the all-pairs average, and the norm of an average of unitary conjugates is at most the norm of the original (eq. (2.10)).
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Theorem 2.7, eq. (2.10)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.clifford_allpairs_le_chain (n : ℕ) (hn : 2 ≤ n) (ρ : UnitaryRep (Cl n)) :
    opNorm (allPairsProjector n localClifford ρ - invariantProjector ρ) ≤
      opNorm (chainProjector n localClifford ρ - invariantProjector ρ) := by sorry

end ConstGapCircuits
