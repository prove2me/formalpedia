-- Prove2me | Theorems.hex_5f.hex_c7.Thm_Formalism_L2_SG_Pf_AllRowsWt_PJ_inv
-- name    : Formalism.L2.SG.Pf.AllRowsWt.PJ_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:09:31.65975+00:00
-- url     : https://prove2.me/theorems/5fc7298e-24ee-5f87-8676-50f7bae87152
-- title:
--   All Rows Wt: PJ inv
-- statement:
--   The All Rows Wt construction uses the PJ inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L200-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L200-L206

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

theorem Formalism.L2.SG.Pf.AllRowsWt.PJ_inv (v : GL (Fin N) (ZMod g)) (h : PJ kk s (v : Matrix (Fin N) (Fin N) (ZMod g))) :
    PJ kk s ((v⁻¹ : GL (Fin N) (ZMod g)) : Matrix (Fin N) (Fin N) (ZMod g)) := by sorry
