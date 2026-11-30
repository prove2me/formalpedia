-- Prove2me | Theorems.hex_59.hex_51.Thm_PI_VolStabS_densAA_of
-- name    : PI.VolStabS.densAA_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:03:19.668286+00:00
-- url     : https://prove2.me/theorems/59518647-3607-577d-8262-def6ed08f1a1
-- title:
--   Vol Stab S: dens AA of
-- statement:
--   The Vol Stab S construction uses the dens AA of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensAAOf.lean#L50-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensAAOf.lean#L50-L88

import Mathlib
import Definitions.hex_83.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHSt
import Definitions.hex_e0.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensFF
import Definitions.hex_ed.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibV
import Definitions.hex_ff.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensTop
import Definitions.hex_f3.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensAAOf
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
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW

theorem PI.VolStabS.densAA_of (hFL : FibLat) (hFF : FFCount) (hR : ResAA) : DensAA := by sorry
