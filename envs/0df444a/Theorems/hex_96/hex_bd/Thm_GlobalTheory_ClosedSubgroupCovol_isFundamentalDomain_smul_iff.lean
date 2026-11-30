-- Prove2me | Theorems.hex_96.hex_bd.Thm_GlobalTheory_ClosedSubgroupCovol_isFundamentalDomain_smul_iff
-- name    : GlobalTheory.ClosedSubgroupCovol.isFundamentalDomain_smul_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:48:15.110152+00:00
-- url     : https://prove2.me/theorems/96bd9a00-27c1-5abc-9d8a-e4d866bfbdab
-- title:
--   Closed Subgroup Covol: is Fundamental Domain smul iff
-- statement:
--   The Closed Subgroup Covol construction uses the is Fundamental Domain smul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFundamentalDomainSmulIff.lean#L38-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFundamentalDomainSmulIff.lean#L38-L48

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
omit [TopologicalSpace K] [IsTopologicalGroup K] [BorelSpace K]

theorem GlobalTheory.ClosedSubgroupCovol.isFundamentalDomain_smul_iff {c : NNReal} (hc : c ≠ 0) (s : Set K) :
    IsFundamentalDomain Γ s (c • μ) ↔ IsFundamentalDomain Γ s μ := by sorry
