-- Prove2me | Theorems.hex_bc.hex_86.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_exists_etaO0_OInf
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_exists_etaO0_OInf
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T19:02:25.194635+00:00
-- url     : https://prove2.me/theorems/bc8651ef-3a33-5ca1-af13-dd0d7cf23baf
-- title:
--   HodgeComputer lemma: globalOneForm exists etaO0 OInf
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_exists_etaO0_OInf` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_81.hex_15.Def_HodgeComputerFPT_GlobalOneForm_Part4A
import Definitions.hex_dd.hex_f7.Def_HodgeComputerFormal_CechDeRham_Core

open FptNormContactSeed FptNormContactMap FptGlobalOneForm

theorem HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_exists_etaO0_OInf :
    (∃ η₀ : KaehlerDifferential K O0Ring, KaehlerDifferential.map K K O0Ring LGamma η₀ = etaL) ∧
    (∃ ηInf : KaehlerDifferential K OInfRing,
      KaehlerDifferential.map K K OInfRing LGammaInf ηInf =
        HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.toAlgHom etaL) := by
  sorry
