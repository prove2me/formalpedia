-- Prove2me | Theorems.hex_5e.hex_f6.Thm_PI_VolStabW_DeterminantAdmissible_isBoxD_upd
-- name    : PI.VolStabW.DeterminantAdmissible.isBoxD_upd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T05:43:19.573993+00:00
-- url     : https://prove2.me/theorems/5ef60752-2375-4691-a903-847c9b01537b
-- title:
--   Determinant Admissible: is Box D upd
-- statement:
--   The Determinant Admissible construction uses the is Box D upd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilStabilizerVolume/DetAdmB.lean#L153-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilStabilizerVolume/DetAdmB.lean#L153-L175

import Mathlib
import Definitions.hex_35.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DetAdmA
import Definitions.hex_48.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DetAdmB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabW PI.VolStabW.DeterminantAdmissible
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Topology Filter Set
  MeasurableSpace
open scoped TensorProduct ENNReal RestrictedProduct
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
open Classical

theorem PI.VolStabW.DeterminantAdmissible.isBoxD_upd {D : ι → ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v)}
    (hD : IsBoxD D) (c : ι) (v : HeightOneSpectrum (𝓞 F)) {C : Set (Fv F v)}
    (hC : IsClopen C ∧ IsCompact C) : IsBoxD (upd D c v C) := by sorry
