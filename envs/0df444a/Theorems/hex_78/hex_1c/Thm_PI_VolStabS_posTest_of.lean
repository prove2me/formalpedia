-- Prove2me | Theorems.hex_78.hex_1c.Thm_PI_VolStabS_posTest_of
-- name    : PI.VolStabS.posTest_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:07:03.553589+00:00
-- url     : https://prove2.me/theorems/781c9bb9-8c48-4e38-9913-04e09b1738cf
-- title:
--   Vol Stab S: pos Test of
-- statement:
--   The Vol Stab S construction uses the pos Test of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/PosTest.lean#L32-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/PosTest.lean#L32-L74

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Definitions.hex_39.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosTest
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct

theorem PI.VolStabS.posTest_of (hN : TestNear) : PosTest := by sorry
