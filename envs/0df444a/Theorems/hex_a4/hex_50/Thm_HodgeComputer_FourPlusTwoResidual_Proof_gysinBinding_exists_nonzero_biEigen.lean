-- Prove2me | Theorems.hex_a4.hex_50.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBinding_exists_nonzero_biEigen
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.gysinBinding_exists_nonzero_biEigen
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T19:05:17.405404+00:00
-- url     : https://prove2.me/theorems/a450ae76-bcad-5c0b-9e14-e0fb434dd1e9
-- title:
--   HodgeComputer lemma: gysinBinding exists nonzero biEigen
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.gysinBinding_exists_nonzero_biEigen` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBinding.lean

import Definitions.hex_31.hex_de.Def_HodgeComputerFPT_DerivedBridge_Base
import Definitions.hex_b1.hex_30.Def_HodgeComputerFPT_DerivedBridge_HC

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham FptNormContactSeed FptNormContactMap

theorem HodgeComputer.FourPlusTwoResidual.Proof.gysinBinding_exists_nonzero_biEigen :
    ∃ w : FptCyclicHomotopy.H_dR_cyclic_zeta genericH_isHomogeneous zeta3K zeta3K_sq_add_add_one 3,
      w ≠ 0 ∧
      FptDerivedBridge.applyPullbackC (c := @Field.toCommRing K _)
        (FptCyclicHomotopy.sigmaTK_comp_sT K FptSymbols.genericH genericH_isHomogeneous
          FptDerivedBridge.genericH_sigmaP3)
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous)
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous) 3 w.1 =
        FptDerivedBridge.negHC (c := @Field.toCommRing K _) w.1 ∧
      FptDerivedBridge.applyPullbackC (c := @Field.toCommRing K _)
        (f := FptDerivedBridge.jA0_cyclic_to_openTH ≫
          (FptCyclicHomotopy.openTH genericH_isHomogeneous).ι)
        (sX := FptDerivedBridge.A0_cyclic.ι ≫
          FptCyclicHomotopy.sT K FptSymbols.genericH genericH_isHomogeneous)
        (by rw [Category.assoc]; exact FptDerivedBridge.jA0_cyclic_to_openTH_comp_sTH)
        FptDerivedBridge.hA0_cyclic_cov
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous) 3 w.1 =
        FptDerivedBridge.zeroHC (c := @Field.toCommRing K _) := by
  sorry
