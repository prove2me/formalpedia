-- Prove2me | Theorems.hex_c9.hex_9a.Thm_PI_VolStabS_densAll_of_four
-- name    : PI.VolStabS.densAll_of_four
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:29:48.997836+00:00
-- url     : https://prove2.me/theorems/c99ad80a-3862-5616-bd3d-90d000ce7cdf
-- title:
--   Vol Stab S: dens All of four
-- statement:
--   The Vol Stab S construction uses the dens All of four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/FibFour.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/FibFour.lean#L61-L65

import Mathlib
import Definitions.hex_e0.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibOfTens
import Definitions.hex_0d.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibFour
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
open MeasureTheory Topology
variable {V X Y : Type} [TopologicalSpace V] [MeasurableSpace V] [TopologicalSpace X]
  [MeasurableSpace X]

theorem PI.VolStabS.densAll_of_four [T2Space X] [OpensMeasurableSpace X] {P : (V → ℝ) → Prop}
    {μ : Measure V} {f : V → Y} {ι : X → Y} {χ : Y → X → ℂ} {ν : Measure X}
    [IsFiniteMeasureOnCompacts ν] {U : Set V} (h1 : NSPhase P μ f χ ν) (h2 : InvDens P μ f ι χ ν)
    (h3 : DensApprox P μ f ι ν U) : DensAll μ f ι ν U := by sorry
