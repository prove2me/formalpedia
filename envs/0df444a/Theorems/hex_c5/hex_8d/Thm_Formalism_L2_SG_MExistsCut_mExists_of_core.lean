-- Prove2me | Theorems.hex_c5.hex_8d.Thm_Formalism_L2_SG_MExistsCut_mExists_of_core
-- name    : Formalism.L2.SG.MExistsCut.mExists_of_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:33:30.470163+00:00
-- url     : https://prove2.me/theorems/c58dadc2-97d9-5890-ab71-352a85210bb8
-- title:
--   MExists Cut: m Exists of core
-- statement:
--   The MExists Cut construction uses the m Exists of core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/MExistsCut.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/MExistsCut.lean#L39-L44

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_94.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MExistsCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.MExistsCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (D)

theorem Formalism.L2.SG.MExistsCut.mExists_of_core (h : MExistsCore D) : MExists D := by sorry
