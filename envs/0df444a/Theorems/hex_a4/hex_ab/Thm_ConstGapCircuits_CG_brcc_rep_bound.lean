-- Prove2me | Theorems.hex_a4.hex_ab.Thm_ConstGapCircuits_CG_brcc_rep_bound
-- name    : ConstGapCircuits.CG.brcc_rep_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:24:33.21196+00:00
-- url     : https://prove2.me/theorems/a4ab73bb-dd3f-59e5-a0ef-04c8153d86af
-- title:
--   Brickwork random Clifford circuit bound for a single representation
-- statement:
--   Let $n\ge2$ and $\rho$ a continuous unitary representation of $\mathrm{Cl}(n)$. Then
--
--   $$\Big\|\mathbb E_{U\sim\nu_{\mathrm{BRCC}}}\rho(U)-\Pi(\rho|\mathrm{Cl}(n))\Big\|\le\frac{79}{80}.$$
--
--   This is the representation-wise content of Theorem 2.14 of the source (also valid for $n=2$), used in eq. (4.8) of the proof of Theorem 4.1.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Theorem 2.14 and eq. (4.8)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.brcc_rep_bound (n : ℕ) (hn : 2 ≤ n) (ρ : UnitaryRep (Cl n)) :
    opNorm (moment (brcc n) ρ - invariantProjector ρ) ≤ 79 / 80 := by sorry

end ConstGapCircuits
