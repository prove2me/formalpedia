-- Prove2me | Theorems.hex_a0.hex_d8.Thm_PI_VolStabS_DeterminantAdmissible_isCountablySpanning_boxes
-- name    : PI.VolStabS.DeterminantAdmissible.isCountablySpanning_boxes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:30:13.136042+00:00
-- url     : https://prove2.me/theorems/a0d8511e-a6c3-542f-b6d7-7ed1a500c80c
-- title:
--   Determinant Admissible: is Countably Spanning boxes
-- statement:
--   The Determinant Admissible construction uses the is Countably Spanning boxes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DetAdmB.lean#L158-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DetAdmB.lean#L158-L160

import Mathlib
import Definitions.hex_3d.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmA
import Definitions.hex_91.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.DeterminantAdmissible
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Topology Filter Set
  MeasurableSpace
open scoped TensorProduct ENNReal RestrictedProduct
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]

theorem PI.VolStabS.DeterminantAdmissible.isCountablySpanning_boxes : IsCountablySpanning (boxes F ι) := by sorry
