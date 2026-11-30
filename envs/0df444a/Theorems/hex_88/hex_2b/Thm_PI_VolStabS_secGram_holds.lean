-- Prove2me | Theorems.hex_88.hex_2b.Thm_PI_VolStabS_secGram_holds
-- name    : PI.VolStabS.secGram_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:53:50.166333+00:00
-- url     : https://prove2.me/theorems/882b29f4-96cb-546b-8f03-4c3be47f7ff6
-- title:
--   Vol Stab S: sec Gram holds
-- statement:
--   The Vol Stab S construction uses the sec Gram holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensVSec.lean#L47-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensVSec.lean#L47-L114

import Mathlib
import Definitions.hex_1b.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVSecSt
import Definitions.hex_ff.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensTop
import Definitions.hex_b4.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct

theorem PI.VolStabS.secGram_holds : SecGram := by sorry
