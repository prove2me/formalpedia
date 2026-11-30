-- Prove2me | Theorems.hex_7e.hex_e5.Thm_PI_VolStabSW_exStab_of_orb
-- name    : PI.VolStabSW.exStab_of_orb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:11:34.340247+00:00
-- url     : https://prove2.me/theorems/7ee5428b-b4f0-4b18-9c49-eafd6f6772bb
-- title:
--   Vol Stab SW: ex Stab of orb
-- statement:
--   The Vol Stab SW construction uses the ex Stab of orb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/ExStabFin.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/ExStabFin.lean#L8-L9

import Definitions.hex_91.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExStabU
import Definitions.hex_59.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoClose
import Definitions.hex_a1.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExStabFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW

theorem PI.VolStabSW.exStab_of_orb (hO : OrbTup) (hI : NuInv) (hF : NuFin) (hN : NuNeZero) : ExStab := by sorry
