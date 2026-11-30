-- Prove2me | Theorems.hex_7e.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_classNum_mul_tail_516b10325f1c
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_classNum_mul_tail_516b10325f1c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:41:33.618381+00:00
-- url     : https://prove2.me/theorems/7e5f64f0-fd3a-5e41-b9fd-a9bcc4531634
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number class Num mul tail 516b10325f1c: P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number class Num mul
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number class Num mul tail 516b10325f1c construction uses the P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number class Num mul tail 516b10325f1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPolyPairNum.lean#L131-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPolyPairNum.lean#L131-L142

import Mathlib
import Definitions.hex_60.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitMore
import Definitions.hex_c9.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPairNum
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Theorems.hex_d6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_eq_sum_ea3335a284c6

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.plainPolynomialPairNumber
open plainPairNumber (term rename_divDiff_eq_sum)
variable {K : Type} [DecidableEq K] {ι : K → Type}
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_classNum_mul_tail_516b10325f1c {σ : Type*} [DecidableEq σ] {q : ℕ} (cls : σ → K → ℤ)
    (L : Fin q → K → ℤ) (z : Fin q → σ) (hz : cls ∘ z = L) (A : MvPolynomial σ ℤ)
    (Q : MvPolynomial (Fin q) ℤ) (W : Ideal (MRing ι O)) :
    classNum cls (A * rename z Q) [] W = ∑ μ ∈ Q.support, Q.coeff μ * classNum cls A (classList L μ) W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«plainPolynomialPairNumber».«classNum_mul_tail» := P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_classNum_mul_tail_516b10325f1c
