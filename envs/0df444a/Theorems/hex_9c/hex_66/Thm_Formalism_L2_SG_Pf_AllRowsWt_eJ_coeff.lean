-- Prove2me | Theorems.hex_9c.hex_66.Thm_Formalism_L2_SG_Pf_AllRowsWt_eJ_coeff
-- name    : Formalism.L2.SG.Pf.AllRowsWt.eJ_coeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:07:03.153012+00:00
-- url     : https://prove2.me/theorems/9c664d54-b617-536b-9402-39b1f2386356
-- title:
--   All Rows Wt: e J coeff
-- statement:
--   The All Rows Wt construction uses the e J coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L166-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L166-L178

import Mathlib
import Definitions.hex_c5.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsTr
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsWt
open Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
variable {g : ℕ} [Fact g.Prime] {N kk s : ℕ}
open Classical

theorem Formalism.L2.SG.Pf.AllRowsWt.eJ_coeff (ψ : AddChar (ZMod g) ℂ) (v : GL (Fin N) (ZMod g)) :
    (eJ g N kk s ψ).coeff v = if PJ kk s (v : Matrix (Fin N) (Fin N) (ZMod g)) then
      (ψ (phiJ kk s (v : Matrix (Fin N) (Fin N) (ZMod g))))⁻¹ /
        ((Finset.univ.filter fun u : GL (Fin N) (ZMod g) => PJ kk s (u : Matrix (Fin N) (Fin N) (ZMod g))).card : ℂ)
      else 0 := by sorry
