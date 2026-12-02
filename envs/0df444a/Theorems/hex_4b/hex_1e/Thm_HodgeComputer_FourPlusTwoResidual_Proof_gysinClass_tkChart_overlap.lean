-- Prove2me | Theorems.hex_4b.hex_1e.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinClass_tkChart_overlap
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.gysinClass_tkChart_overlap
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T18:26:11.309153+00:00
-- url     : https://prove2.me/theorems/4b1e7031-b64c-5e9e-a288-4408764a2be3
-- title:
--   HodgeComputer lemma: gysinClass tkChart overlap
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.gysinClass_tkChart_overlap` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinClass.lean

import Definitions.hex_60.hex_71.Def_HodgeComputerFPT_GysinClass_Charts

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptNormContactSeed FptNormContactMap FptCech FptGysinClass

theorem HodgeComputer.FourPlusTwoResidual.Proof.gysinClass_tkChart_overlap (k ℓ : Fin 4) :
    let W := tkOpen4 k ⊓ tkOpen4 ℓ
    let hk : W ≤ tkOpen4 k := inf_le_left
    let hℓ : W ≤ tkOpen4 ℓ := inf_le_right
    let resk := secRes sTK hk
    let resℓ := secRes sTK hℓ
    let L := resℓ (tkChartSecEquiv ℓ (tkCoordAlg ℓ k))
    let Linv := resk (tkChartSecEquiv k (tkCoordAlg k ℓ))
    L * Linv = 1 ∧
    (∀ j : Fin 4, resℓ (tkChartSecEquiv ℓ (tkCoordAlg ℓ j)) =
      L * resk (tkChartSecEquiv k (tkCoordAlg k j))) ∧
    resℓ (tkChartSecEquiv ℓ (tkUAlg ℓ)) =
      L ^ 2 * resk (tkChartSecEquiv k (tkUAlg k)) := by
  sorry
