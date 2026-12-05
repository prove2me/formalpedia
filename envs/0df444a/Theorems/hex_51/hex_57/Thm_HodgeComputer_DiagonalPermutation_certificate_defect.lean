-- Prove2me | Theorems.hex_51.hex_57.Thm_HodgeComputer_DiagonalPermutation_certificate_defect
-- name    : HodgeComputer.DiagonalPermutation.certificate_defect
-- status  : Open
-- author  : @pageman
-- created : 2026-12-05T11:03:34.394107+00:00
-- url     : https://prove2.me/theorems/515781d5-a911-5b3d-94a1-cf9d6c2132ba
-- title:
--   Defect-form certificate for the DiagonalPermutation normal chart
-- statement:
--   There exist a nonzero homogeneous polynomial $S$, relatively prime to the DiagonalPermutation sextic $F$, five polynomials $W_j$ homogeneous of degree $\deg S + 1$, and a polynomial $Q$ such that the cleared defect of the normal-chart vector field equals $F^2 Q$: $$\operatorname{defect}\bigl(F, A, D, 1, N\bigr) = F^2 Q, \qquad D = (\partial_0 F) S,$$ where $N$ is the normal-chart numerator built from $S$ and $W$. By the proved identities `NormalChart.residue_eq_divergenceNumerator` and `NormalChart.directional_eq_source`, this is the defect form of the residue equation for `normalChart_residue_solvable`.
-- source:
--   Child node of the TC-A1 reduction of HodgeComputer.DiagonalPermutation.normalChart_residue_solvable (Prove2Me mission: Simultaneous permutations, standard sector); template: HodgeComputer.RankOneBiquartic.certificate_defect.

import Definitions.hex_8b.hex_62.Def_HodgeComputerDiagonalPermutation
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart

set_option autoImplicit false
open HodgeComputer HodgeComputer.DiagonalPermutation

theorem HodgeComputer.DiagonalPermutation.certificate_defect :
    ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S ≠ 0 ∧ S.IsHomogeneous S.totalDegree ∧ IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (S.totalDegree + 1)) ∧
      defect F A (NormalChart.denominator F S) 1 (NormalChart.numerator F A S W) = F ^ 2 * Q := by sorry
