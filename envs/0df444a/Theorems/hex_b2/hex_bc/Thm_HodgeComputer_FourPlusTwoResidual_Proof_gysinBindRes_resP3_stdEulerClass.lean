-- Prove2me | Theorems.hex_b2.hex_bc.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindRes_resP3_stdEulerClass
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.gysinBindRes_resP3_stdEulerClass
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T19:03:46.740433+00:00
-- url     : https://prove2.me/theorems/b2bc0839-b09c-5b1a-8ca9-4920eb5467ce
-- title:
--   HodgeComputer lemma: gysinBindRes resP3 stdEulerClass
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.gysinBindRes_resP3_stdEulerClass` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindRes.lean

import Definitions.hex_31.hex_de.Def_HodgeComputerFPT_DerivedBridge_Base
import Definitions.hex_b1.hex_30.Def_HodgeComputerFPT_DerivedBridge_HC
import Definitions.hex_25.hex_d0.Def_HodgeComputerFPT_ResidueLawAPI
import Definitions.hex_b3.hex_7a.Def_HodgeComputerFPT_GysinBindP3_Public2

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham FptNormContactSeed FptNormContactMap
open FptGysinBindAlg FptGysinBindP3

theorem HodgeComputer.FourPlusTwoResidual.Proof.gysinBindRes_resP3_stdEulerClass
    {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ)
    (he : ∑ j : Fin 4, e j = 4 * N - 4) :
    FptResidueLaw.resP3 K
        (FptDerivedBridge.castH_dR
          (rfl : (@Field.toCommRing K _) = (inferInstance : CommRing K))
          (by simpa using FptDerivedBridge.sP3_eq_cyclic_sP3)
          (Subsingleton.elim _ _) 6
          (stdEulerClass hN e he)) =
      if e = diagExpP3 N then 1 else 0 := by
  sorry
