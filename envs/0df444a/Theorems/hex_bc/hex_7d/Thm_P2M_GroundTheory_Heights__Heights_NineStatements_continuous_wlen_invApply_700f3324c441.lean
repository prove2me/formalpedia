-- Prove2me | Theorems.hex_bc.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_continuous_wlen_invApply_700f3324c441
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_continuous_wlen_invApply_700f3324c441
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:12:49.045178+00:00
-- url     : https://prove2.me/theorems/bc7da306-00e4-5f41-abb5-5ffe909010fa
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements continuous wlen inv Apply 700f3324c441: P2 M Ground Theory Heights  Heights Nine Statements continuous wlen inv Apply 700f3324c441
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements continuous wlen inv Apply 700f3324c441 construction uses the P2 M Ground Theory Heights  Heights Nine Statements continuous wlen inv Apply 700f3324c441 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L52-L61

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_f1.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MeasureInterEqOfIsFundamentalDomain
import Definitions.hex_b3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfoldingIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder
universe u
open GroundTheory.Heights₂.Heights.FiniteCovolume
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [NumberField F] [IsTotallyReal F] [IsTotallyComplex E]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_continuous_wlen_invApply_700f3324c441 {h : HermitianForm F E W} {v : Basis ι E W} (M : Majorant h v)
    (c : InfinitePlace E → ℝ) (y : InfinitePlace E → ι → ℂ) :
    Continuous fun g : archUnitary h v => wlen M c (invApply g y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«continuous_wlen_invApply» := P2M_GroundTheory_Heights__Heights_NineStatements_continuous_wlen_invApply_700f3324c441
