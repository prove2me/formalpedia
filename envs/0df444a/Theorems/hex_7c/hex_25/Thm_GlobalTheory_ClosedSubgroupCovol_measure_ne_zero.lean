-- Prove2me | Theorems.hex_7c.hex_25.Thm_GlobalTheory_ClosedSubgroupCovol_measure_ne_zero
-- name    : GlobalTheory.ClosedSubgroupCovol.measure_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:48:17.613343+00:00
-- url     : https://prove2.me/theorems/7c2559b6-ad8c-52c6-b316-4c4dd43b94c9
-- title:
--   Closed Subgroup Covol: measure ne zero
-- statement:
--   The Closed Subgroup Covol construction uses the measure ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFundamentalDomainSmulIff.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFundamentalDomainSmulIff.lean#L19-L21

import Mathlib
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_66.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFundamentalDomainSmulIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.ClosedSubgroupCovol
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [MeasurableSpace K]
  [BorelSpace K] (Γ : Subgroup K) (μ : Measure K)
omit [IsTopologicalGroup K] [BorelSpace K]

theorem GlobalTheory.ClosedSubgroupCovol.measure_ne_zero [Countable Γ] [μ.IsHaarMeasure] {s : Set K}
    (hs : IsFundamentalDomain Γ s μ) : μ s ≠ 0 := by sorry
