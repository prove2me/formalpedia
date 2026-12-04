-- Prove2me | Theorems.hex_6e.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_stabilizerCovolumeFinite_closed_5e0cdbd3c009
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_stabilizerCovolumeFinite_closed_5e0cdbd3c009
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:12:36.801464+00:00
-- url     : https://prove2.me/theorems/6ead6a21-3133-5fbd-8ce6-4be5b6f44905
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements stabilizer Covolume Finite closed 5e0cdbd3c009: P2 M Ground Theory Heights  Heights Nine Statements stabilizer Covolume Finite closed 5e0cdbd3c009
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements stabilizer Covolume Finite closed 5e0cdbd3c009 construction uses the P2 M Ground Theory Heights  Heights Nine Statements stabilizer Covolume Finite closed 5e0cdbd3c009 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L204-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L204-L221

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_stabilizerCovolumeFinite_closed_5e0cdbd3c009 {W : Type u} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (h : HermitianForm F E W) (v : Basis ι E W) : StabilizerCovolumeFinite.Statement h v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«stabilizerCovolumeFinite_closed» := P2M_GroundTheory_Heights__Heights_NineStatements_stabilizerCovolumeFinite_closed_5e0cdbd3c009
