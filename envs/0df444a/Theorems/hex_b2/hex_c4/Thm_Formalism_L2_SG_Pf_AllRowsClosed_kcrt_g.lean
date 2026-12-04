-- Prove2me | Theorems.hex_b2.hex_c4.Thm_Formalism_L2_SG_Pf_AllRowsClosed_kcrt_g
-- name    : Formalism.L2.SG.Pf.AllRowsClosed.kcrt_g
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:53:22.428335+00:00
-- url     : https://prove2.me/theorems/b2c4ff62-01dd-5a64-8253-141903e59afb
-- title:
--   All Rows Closed: kcrt g
-- statement:
--   The All Rows Closed construction uses the kcrt g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsClosed.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsClosed.lean#L33-L37

import Mathlib
import Definitions.hex_84.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtOne
import Definitions.hex_bf.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKer
import Definitions.hex_54.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKCRT
import Definitions.hex_c5.hex_74.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RhoSurjPf
import Definitions.hex_60.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFwdPf
import Definitions.hex_7d.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsClosed
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.AllRowsClosed.kcrt_g (k : Fin 2) : KCRT X.B.I (D.host.g (1 - k)) (D.host.g k) := by sorry
