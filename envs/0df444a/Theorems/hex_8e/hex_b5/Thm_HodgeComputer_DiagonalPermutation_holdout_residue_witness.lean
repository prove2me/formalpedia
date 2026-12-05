-- Prove2me | Theorems.hex_8e.hex_b5.Thm_HodgeComputer_DiagonalPermutation_holdout_residue_witness
-- name    : HodgeComputer.DiagonalPermutation.holdout_residue_witness
-- status  : Open
-- author  : @pageman
-- created : 2026-12-05T11:18:28.089354+00:00
-- url     : https://prove2.me/theorems/8eb5a333-7b99-50b4-b131-80b6d4bb41b4
-- title:
--   DiagonalPermutation: residue witness for the HoldoutCover route
-- statement:
--   For the DiagonalPermutation sextic instance $(F, A)$ on the normal chart, there exist polynomials $S$, $W = (W_0, \dots, W_4)$ and $Q$ such that $S$ is coprime to $F$ and the normal-chart residue satisfies $$\mathrm{residue}\, F\, A\, S\, W = F \cdot Q.$$ This is the single remaining computation for the HoldoutCover route to the root certificate of the DiagonalPermutation mission: with $D = \mathrm{normal}(F) \cdot S$ and $N$ the normal-chart numerator built from $S$ and $W$, the directional equation holds identically (NormalChart.directional_eq_source), the residue equals the divergence numerator (NormalChart.residue_eq_divergenceNumerator), and HodgeComputer.Formal.HoldoutCover.hasCertificate_of_normalized then yields the certificate. The statement is implied by the mission leaf normalChart_residue_solvable, whose extra homogeneity side conditions on $S$ and $W$ are not needed on this route.
-- source:
--   Prove2Me mission HodgeComputer.DiagonalPermutation (root be901a67-adc3-4525-b8cd-0c5eff1d3727); instance data https://github.com/hodge-computer/sextics/blob/83fbf5c9a0afe9136ce4f1ed324d085a2c899bd0/data/diagonal-permutation/instance.rec

import Definitions.hex_8b.hex_62.Def_HodgeComputerDiagonalPermutation
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart

set_option autoImplicit false
open HodgeComputer HodgeComputer.DiagonalPermutation

theorem HodgeComputer.DiagonalPermutation.holdout_residue_witness :
    ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      IsRelPrime F S ∧ NormalChart.residue F A S W = F * Q := by sorry
