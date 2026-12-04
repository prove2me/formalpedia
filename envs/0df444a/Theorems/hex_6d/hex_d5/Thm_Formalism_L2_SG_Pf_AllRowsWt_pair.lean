-- Prove2me | Theorems.hex_6d.hex_d5.Thm_Formalism_L2_SG_Pf_AllRowsWt_pair
-- name    : Formalism.L2.SG.Pf.AllRowsWt.pair
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:05:50.518876+00:00
-- url     : https://prove2.me/theorems/6dd5c36d-00cb-59eb-a986-9f217106b108
-- title:
--   All Rows Wt: pair
-- statement:
--   The All Rows Wt construction uses the pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsWt.lean#L21-L23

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

theorem Formalism.L2.SG.Pf.AllRowsWt.pair (hc : c ≠ 0) {a b : ℕ} (h : posN kk s b = posN kk s a + 1) : (tN kk s c a)⁻¹ * tN kk s c b = c := by sorry
