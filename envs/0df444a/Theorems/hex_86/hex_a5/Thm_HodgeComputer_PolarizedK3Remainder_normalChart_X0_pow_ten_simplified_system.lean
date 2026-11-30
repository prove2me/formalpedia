-- Prove2me | Theorems.hex_86.hex_a5.Thm_HodgeComputer_PolarizedK3Remainder_normalChart_X0_pow_ten_simplified_system
-- name    : HodgeComputer.PolarizedK3Remainder.normalChart_X0_pow_ten_simplified_system
-- status  : Open
-- author  : @pageman
-- created : 2026-11-28T09:08:54.600057+00:00
-- url     : https://prove2.me/theorems/86a58c3c-7b3e-4b6a-ae7d-d77f2854f2af
-- title:
--   Simplified degree-eleven Koszul system at $X_0^{10}$
-- statement:
--   Let $F$ and $A$ be the polarized-k3-remainder instance and set $S=X_0^{10}$. Prove that there exist homogeneous $W_j$ of degree $11$ and a quotient $Q$ such that
--   $$\operatorname{residue}_{F,A}(S,W)=F\cdot Q.$$
--   With the vanishing $\partial_{j+1}S=0$ this is the simplified Koszul/gauge form of `normalChart_X0_pow_ten_divNum_e2` (Alpöge lift 2). Formalization Note: the statement is the residue form; the divNum form follows by the proved NormalChart identity.
-- source:
--   docs/05-computation.md §5.2–5.3; NormalChart.residue at S=X0^10; Alpöge lift 2; shivm Koszul

import Definitions.hex_47.hex_d1.Def_HodgeComputerPolarizedK3Remainder
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_ad.hex_bd.Def_DiamondCertificate
set_option autoImplicit false
set_option allowUnsafeReducibility true
attribute [reducible] HodgeComputer.PolarizedK3Remainder.n
open HodgeComputer HodgeComputer.PolarizedK3Remainder MvPolynomial

theorem HodgeComputer.PolarizedK3Remainder.normalChart_X0_pow_ten_simplified_system :
    let S : AmbientPoly n := (MvPolynomial.X (R := ℂ) (0 : Fin 6)) ^ (10 : ℕ)
    ∃ (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      (∀ j, (W j).IsHomogeneous 11) ∧
      NormalChart.residue F A S W = F * Q := by sorry
