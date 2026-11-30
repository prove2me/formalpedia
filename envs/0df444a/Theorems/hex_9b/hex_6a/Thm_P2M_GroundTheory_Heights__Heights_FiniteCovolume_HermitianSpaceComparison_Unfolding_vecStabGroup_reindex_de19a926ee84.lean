-- Prove2me | Theorems.hex_9b.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_vecStabGroup_reindex_de19a926ee84
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_vecStabGroup_reindex_de19a926ee84
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:27:46.93438+00:00
-- url     : https://prove2.me/theorems/9b6ada3a-9d46-5cdd-bfa3-03e66add9435
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison Unfolding vec Stab Group reindex de19a926ee84: P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Compar
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison Unfolding vec Stab Group reindex de19a926ee84 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Hermitian Space Comparison Unfolding vec Stab Group reindex de19a926ee84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/MeasureInterEqOfIsFundamentalDomain.lean#L378-L385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/MeasureInterEqOfIsFundamentalDomain.lean#L378-L385

import Mathlib
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_29.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnfoldingIntegral
import Definitions.hex_75.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDiscreteFundamentalDomain
import Definitions.hex_97.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PScalingLaw
import Definitions.hex_fb.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDualIndexFinite
import Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis
import Definitions.hex_f1.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MeasureInterEqOfIsFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
open Reindex
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_vecStabGroup_reindex_de19a926ee84 (h : HermitianForm F E W) (v : Basis ι E W) (e : ι ≃ κ)
    (La : AddSubgroup W) (x₀ : W) :
    (vecStabGroup h v La x₀).map (archReindexEquiv h v e).toMonoidHom =
      vecStabGroup h (v.reindex e) La x₀ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«HermitianSpaceComparison».«Unfolding».«vecStabGroup_reindex» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_vecStabGroup_reindex_de19a926ee84
