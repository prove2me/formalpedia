-- Prove2me | Theorems.hex_57.hex_37.Thm_HodgeComputer_FourPlusTwoResidual_Proof_normContactMap_offGraph_poly
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_offGraph_poly
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T16:04:32.204846+00:00
-- url     : https://prove2.me/theorems/5737037b-0d2d-5014-9013-a2260ee5ffd1
-- title:
--   HodgeComputer lemma: normContactMap offGraph poly
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_offGraph_poly` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNormContactMap.lean

import Definitions.hex_5d.hex_71.Def_HodgeComputerFPT_NormContactMap_Dominant

open FptNormContactMap

theorem HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_offGraph_poly :
    ∃ (D : ℕ) (F0 : MvPolynomial (Fin 4) K),
      0 < D ∧ F0 ≠ 0 ∧ F0.IsHomogeneous D ∧
      MvPolynomial.map kToLGamma F0 ∈ Ideal.span ({Q2_L, h_L} : Set (MvPolynomial (Fin 4) LGamma)) := by
  sorry
