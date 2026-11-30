-- Prove2me | Theorems.hex_ad.hex_db.Thm_ConstGapCircuits_CG_clifford_three_local_gap
-- name    : ConstGapCircuits.CG.clifford_three_local_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:02:27.114623+00:00
-- url     : https://prove2.me/theorems/addb4e1f-4b00-4064-bff9-0d3dc656a4a3
-- title:
--   Three-qubit Clifford local gap $3/5$
-- statement:
--   Let $n\ge3$, $\rho$ a continuous unitary representation of $\mathrm{Cl}(n)$, and consider two adjacent bonds $\{j,j+1\}$, $\{j+1,j+2\}$. With $A=1-\Pi(\rho|\mathrm{LCl}(\{j,j+1\},n))$ and $B=1-\Pi(\rho|\mathrm{LCl}(\{j+1,j+2\},n))$,
--
--   $$(A+B)^2\succeq\tfrac35\,(A+B).$$
--
--   This is (2.12) of the source, which follows from Corollary 2.5 ($\|(\Pi_{ab}+\Pi_{bc})/2-\Pi_{abc}\|\le 1-\tfrac3{10}$) via Jordan's lemma for two projectors.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Corollary 2.5 and eq. (2.12)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.clifford_three_local_gap (n : ℕ) (hn : 3 ≤ n) (ρ : UnitaryRep (Cl n))
    (j j' : Fin (n - 1)) (hj : j'.val = j.val + 1) :
    let A : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := 1 - subgroupProjector (localClifford (edgeSupport n j)) ρ
    let B : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := 1 - subgroupProjector (localClifford (edgeSupport n j')) ρ
    ((A + B) ^ 2 - ((3 / 5 : ℝ) : ℂ) • (A + B)).PosSemidef := by sorry

end ConstGapCircuits
