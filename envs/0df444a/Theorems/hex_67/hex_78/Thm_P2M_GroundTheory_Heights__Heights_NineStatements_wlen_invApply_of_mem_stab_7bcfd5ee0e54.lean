-- Prove2me | Theorems.hex_67.hex_78.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_wlen_invApply_of_mem_stab_7bcfd5ee0e54
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_wlen_invApply_of_mem_stab_7bcfd5ee0e54
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:12:41.571181+00:00
-- url     : https://prove2.me/theorems/67781028-b110-53cf-a2fa-856cb1cf1fdd
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements wlen inv Apply of mem stab 7bcfd5ee0e54: P2 M Ground Theory Heights  Heights Nine Statements wlen inv Apply of mem stab 7bcfd5ee0e54
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements wlen inv Apply of mem stab 7bcfd5ee0e54 construction uses the P2 M Ground Theory Heights  Heights Nine Statements wlen inv Apply of mem stab 7bcfd5ee0e54 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L33-L48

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_wlen_invApply_of_mem_stab_7bcfd5ee0e54 {h : HermitianForm F E W} {v : Basis ι E W} (M : Majorant h v)
    (c : InfinitePlace E → ℝ) {k : archUnitary h v} (hk : k ∈ M.stab) (y : InfinitePlace E → ι → ℂ) :
    wlen M c (invApply k y) = wlen M c y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«wlen_invApply_of_mem_stab» := P2M_GroundTheory_Heights__Heights_NineStatements_wlen_invApply_of_mem_stab_7bcfd5ee0e54
