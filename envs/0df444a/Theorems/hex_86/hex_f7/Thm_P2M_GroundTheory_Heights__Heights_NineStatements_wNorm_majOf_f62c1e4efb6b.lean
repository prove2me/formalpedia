-- Prove2me | Theorems.hex_86.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_wNorm_majOf_f62c1e4efb6b
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_wNorm_majOf_f62c1e4efb6b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:12:52.553857+00:00
-- url     : https://prove2.me/theorems/86f7616e-a610-599f-bb9c-7038d3764dd5
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements w Norm maj Of f62c1e4efb6b: P2 M Ground Theory Heights  Heights Nine Statements w Norm maj Of f62c1e4efb6b
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements w Norm maj Of f62c1e4efb6b construction uses the P2 M Ground Theory Heights  Heights Nine Statements w Norm maj Of f62c1e4efb6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L251-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L251-L262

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
open GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
attribute [local instance] archMulAction
variable {F : Type*} {E : Type} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E] [IsCMField E]
variable {W : Type u} [AddCommGroup W] [Module E W] {N : ℕ}
variable (h : HermitianForm F E W) (v : Basis (Fin N) E W)

theorem P2M_GroundTheory_Heights__Heights_NineStatements_wNorm_majOf_f62c1e4efb6b (M : Majorant h v) (c : InfinitePlace E → ℝ) (y : InfinitePlace E → Fin N → ℂ) :
    wlen M c y = wNorm (majOf M) c y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«wNorm_majOf» := P2M_GroundTheory_Heights__Heights_NineStatements_wNorm_majOf_f62c1e4efb6b
