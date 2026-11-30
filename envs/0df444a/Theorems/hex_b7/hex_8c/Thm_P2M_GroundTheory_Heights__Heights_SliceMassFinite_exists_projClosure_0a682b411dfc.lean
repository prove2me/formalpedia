-- Prove2me | Theorems.hex_b7.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_SliceMassFinite_exists_projClosure_0a682b411dfc
-- name    : P2M_GroundTheory_Heights__Heights_SliceMassFinite_exists_projClosure_0a682b411dfc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:19:19.742674+00:00
-- url     : https://prove2.me/theorems/b78cb1bf-a47f-5fa9-a85b-a38994d07822
-- title:
--   P2 M Ground Theory Heights  Heights Slice Mass Finite exists proj Closure 0a682b411dfc: P2 M Ground Theory Heights  Heights Slice Mass Finite exists proj Closure 0a682b411dfc
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Mass Finite exists proj Closure 0a682b411dfc construction uses the P2 M Ground Theory Heights  Heights Slice Mass Finite exists proj Closure 0a682b411dfc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceMassFinite.lean#L15-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceMassFinite.lean#L15-L62

import Mathlib
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_64.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartHomogenise
import Definitions.hex_7b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_MeasurableOfContinuousOnNeZero
import Definitions.hex_9d.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceMassFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory ComplexSets
open scoped nonZeroDivisors
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_SliceMassFinite_exists_projClosure_0a682b411dfc {n e : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) (ℓ : Fin n → ℂ)
    (hI : I.IsPrime) (hℓ : linForm ℓ - 1 ∈ I)
    (hdim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) = ((e + 1 : ℕ) : WithBot ℕ∞)) :
    ∃ (W : Ideal (MvPolynomial (Fin n) ℂ)) (F : MvPolynomial (Fin (e + 2) × Fin n) ℂ),
      IsProjPrime W ∧ IsChowForm W (e + 2) F ∧ linForm ℓ ∉ W ∧ W ⊔ Ideal.span {linForm ℓ - 1} = I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceMassFinite».«exists_projClosure» := P2M_GroundTheory_Heights__Heights_SliceMassFinite_exists_projClosure_0a682b411dfc
