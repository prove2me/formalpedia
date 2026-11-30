-- Prove2me | Theorems.hex_76.hex_af.Thm_PI_VolStabS_densVLat_of
-- name    : PI.VolStabS.densVLat_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:03:00.716805+00:00
-- url     : https://prove2.me/theorems/76af320a-a578-5a56-a784-76a776ff8892
-- title:
--   Vol Stab S: dens VLat of
-- statement:
--   The Vol Stab S construction uses the dens VLat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensVCore.lean#L36-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensVCore.lean#L36-L56

import Mathlib
import Definitions.hex_80.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVNA
import Definitions.hex_f2.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVGlue
import Definitions.hex_ff.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensTop
import Definitions.hex_a6.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVCore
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
  Topology
open scoped TensorProduct

theorem PI.VolStabS.densVLat_of (hP1 : HenselCount) (hP2 : CosDens) (hT : TensAll) (hF : GramFilt) :
    DensVLat := by sorry
