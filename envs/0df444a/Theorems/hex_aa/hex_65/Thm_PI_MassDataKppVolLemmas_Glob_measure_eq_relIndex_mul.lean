-- Prove2me | Theorems.hex_aa.hex_65.Thm_PI_MassDataKppVolLemmas_Glob_measure_eq_relIndex_mul
-- name    : PI.MassDataKppVolLemmas.Glob_measure_eq_relIndex_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:23:23.024001+00:00
-- url     : https://prove2.me/theorems/aa6516c7-10d9-4f8c-a2b3-cf9f2a9e5588
-- title:
--   Mass Data Kpp Vol Lemmas: Glob measure eq rel Index mul
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Glob measure eq rel Index mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/GlobMeasureEqRelIndexMul.lean#L22-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/GlobMeasureEqRelIndexMul.lean#L22-L62

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Definitions.hex_bb.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_LatticeOfEntriesIntegral
import Definitions.hex_ce.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_CoordFin
import Definitions.hex_c7.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_GlobMeasureEqRelIndexMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Topology Filter
open scoped ENNReal TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst)
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]

theorem PI.MassDataKppVolLemmas.Glob_measure_eq_relIndex_mul (μ : Measure G) [μ.IsMulLeftInvariant] (K H : Subgroup G)
    (hle : H ≤ K) (ho : IsOpen (H : Set G)) (hi : H.relIndex K ≠ 0) :
    μ K = (H.relIndex K : ℝ≥0∞) * μ H := by sorry
