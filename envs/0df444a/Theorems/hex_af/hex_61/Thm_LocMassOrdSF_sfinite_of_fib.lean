-- Prove2me | Theorems.hex_af.hex_61.Thm_LocMassOrdSF_sfinite_of_fib
-- name    : LocMassOrdSF.sfinite_of_fib
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:51:54.957829+00:00
-- url     : https://prove2.me/theorems/af61e8d3-650b-5dae-95d8-91731e21851b
-- title:
--   Loc Mass Ord SF: sfinite of fib
-- statement:
--   The Loc Mass Ord SF construction uses the sfinite of fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/SelfDualMeasureSFinite.lean#L214-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/SelfDualMeasureSFinite.lean#L214-L266

import Definitions.hex_f5.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_Development
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdSF
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix
open scoped TensorProduct

theorem LocMassOrdSF.sfinite_of_fib {V X Y : Type} [TopologicalSpace V] [MeasurableSpace V]
    [OpensMeasurableSpace V] [T2Space V] [LocallyCompactSpace V] [SecondCountableTopology V]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure V} {f : V → Y} {ι : X → Y}
    {U : Set V} (hU : IsOpen U) {ν : Measure X} {fib : X → Measure V}
    (h : IsFibreFamily μ f ι U ν Set.univ fib) (b : X) : SFinite (fib b) := by sorry
