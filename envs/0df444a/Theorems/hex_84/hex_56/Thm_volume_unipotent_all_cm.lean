-- Prove2me | Theorems.hex_84.hex_56.Thm_volume_unipotent_all_cm
-- name    : volume_unipotent_all_cm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:20:25.517679+00:00
-- url     : https://prove2.me/theorems/8456c83a-4684-5acc-9613-d35fb03d41be
-- title:
--   volume unipotent all cm: volume unipotent all cm
-- statement:
--   The volume unipotent all cm construction uses the volume unipotent all cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/VolSemiDirect.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/VolSemiDirect.lean#L12-L17

import Mathlib
import Definitions.hex_36.hex_54.Def_Formalism_PeriodIntegrals_VolSemiDirect
import Definitions.hex_ff.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_VolumeUnipotentOfModulusOne
import Definitions.hex_e7.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjContAll
import Definitions.hex_ab.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjRat
import Definitions.hex_ea.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_HasStableRangeOne
import Definitions.hex_90.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_OrthogonalInvarianceOfStableRankOne
import Definitions.hex_70.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_CoordW
import Definitions.hex_2a.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_CoordAll
import Definitions.hex_ee.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModOne
import Definitions.hex_3d.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_VolSemiDirect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem volume_unipotent_all_cm : PI.VolSemiDirect.VolumeUnipotentAllCM := by sorry
