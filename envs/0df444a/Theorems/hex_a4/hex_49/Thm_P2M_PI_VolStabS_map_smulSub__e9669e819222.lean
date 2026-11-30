-- Prove2me | Theorems.hex_a4.hex_49.Thm_P2M_PI_VolStabS_map_smulSub__e9669e819222
-- name    : P2M_PI_VolStabS_map_smulSub__e9669e819222
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:43:56.491849+00:00
-- url     : https://prove2.me/theorems/a4490b56-23a2-4c6b-af52-e8c3184d3a78
-- title:
--   P2 M PI Vol Stab S map smul Sub  e9669e819222: P2 M PI Vol Stab S map smul Sub  e9669e819222
-- statement:
--   The P2 M PI Vol Stab S map smul Sub  e9669e819222 construction uses the P2 M PI Vol Stab S map smul Sub  e9669e819222 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensHH.lean#L169-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensHH.lean#L169-L176

import Mathlib
import Definitions.hex_1f.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHL
import Definitions.hex_30.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVDx
import Definitions.hex_17.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHH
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
  Matrix

theorem P2M_PI_VolStabS_map_smulSub__e9669e819222 {K V X : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup X]
    [Module K X] (D : V →+ X) (hDs : ∀ (t : K) w, D (t • w) = t • D w) (t : K)
    (L : AddSubgroup V) : (smulSub t L).map D = smulSub t (L.map D) := by sorry

alias «PI».«VolStabS».«map_smulSub'» := P2M_PI_VolStabS_map_smulSub__e9669e819222
