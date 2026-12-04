-- Prove2me | Theorems.hex_9b.hex_fa.Thm_Formalism_L2_SG_Pf_AllRowsWt_phiJ_conj
-- name    : Formalism.L2.SG.Pf.AllRowsWt.phiJ_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:18:44.643213+00:00
-- url     : https://prove2.me/theorems/9bfab7a1-28e2-5be4-9d6b-44caf05036e9
-- title:
--   All Rows Wt: phi J conj
-- statement:
--   The All Rows Wt construction uses the phi J conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L34-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L34-L59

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
variable {g : ℕ} [Fact g.Prime] {N : ℕ} (kk s : ℕ) (c : ZMod g)

theorem Formalism.L2.SG.Pf.AllRowsWt.phiJ_conj (hc : c ≠ 0) (u : Matrix (Fin N) (Fin N) (ZMod g)) :
    phiJ kk s (diagonal (fun i : Fin N => (tN kk s c i)⁻¹) * u * diagonal (fun i : Fin N => tN kk s c i)) =
      c * phiJ kk s u := by sorry
