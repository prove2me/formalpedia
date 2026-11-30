-- Prove2me | Theorems.hex_a1.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_hf_smul_a82d5b8e5559
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_hf_smul_a82d5b8e5559
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:10:15.933715+00:00
-- url     : https://prove2.me/theorems/a1d6a495-eaa8-532d-bbb3-5239ef6d815d
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements hf smul a82d5b8e5559: P2 M Ground Theory Heights  Heights Nine Statements hf smul a82d5b8e5559
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements hf smul a82d5b8e5559 construction uses the P2 M Ground Theory Heights  Heights Nine Statements hf smul a82d5b8e5559 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L13-L18

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_b8.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfolding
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
open NumberField MeasureTheory GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open scoped ENNReal Matrix ComplexOrder

theorem P2M_GroundTheory_Heights__Heights_NineStatements_hf_smul_a82d5b8e5559 {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (σ : R →+* R) (r : R)
    (J : Matrix ι ι R) (x y : ι → R) :
    ReciprocityTheory.ChartRestriction.G.SA.hf σ (r • J) x y = r * ReciprocityTheory.ChartRestriction.G.SA.hf σ J x y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«hf_smul» := P2M_GroundTheory_Heights__Heights_NineStatements_hf_smul_a82d5b8e5559
