-- Prove2me | Theorems.hex_7e.hex_e0.Thm_Formalism_L2_SG_Pf_AllRowsWt_T_conj_val
-- name    : Formalism.L2.SG.Pf.AllRowsWt.T_conj_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:05:43.843834+00:00
-- url     : https://prove2.me/theorems/7ee0d29f-17cd-5afa-8d41-7d0d6b01f234
-- title:
--   All Rows Wt: T conj val
-- statement:
--   The All Rows Wt construction uses the T conj val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L76-L79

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
variable {g : ℕ} [Fact g.Prime] {N : ℕ} (kk s : ℕ) (c : ZMod g) (hc : c ≠ 0)
include hc

theorem Formalism.L2.SG.Pf.AllRowsWt.T_conj_val (u : GL (Fin N) (ZMod g)) :
    (((T kk s c hc)⁻¹ * u * T kk s c hc : GL (Fin N) (ZMod g)) : Matrix (Fin N) (Fin N) (ZMod g)) =
      diagonal (fun i : Fin N => (tN kk s c i)⁻¹) * (u : Matrix (Fin N) (Fin N) (ZMod g)) *
        diagonal (fun i : Fin N => tN kk s c i) := by sorry
