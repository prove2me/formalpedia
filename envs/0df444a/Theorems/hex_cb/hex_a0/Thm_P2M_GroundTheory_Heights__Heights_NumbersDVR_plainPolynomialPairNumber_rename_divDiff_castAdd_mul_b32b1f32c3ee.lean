-- Prove2me | Theorems.hex_cb.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_rename_divDiff_castAdd_mul_b32b1f32c3ee
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_rename_divDiff_castAdd_mul_b32b1f32c3ee
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:41:10.10513+00:00
-- url     : https://prove2.me/theorems/cba05a5f-b084-5eee-9c9c-231155280aa9
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number rename div Diff cast Add mul b32b1f32c3ee: P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number ren
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number rename div Diff cast Add mul b32b1f32c3ee construction uses the P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number rename div Diff cast Add mul b32b1f32c3ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPolyPairNum.lean#L117-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPolyPairNum.lean#L117-L126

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_rename_divDiff_castAdd_mul_b32b1f32c3ee {N q : ℕ} (i : Fin N) (G : MvPolynomial (Fin N) ℤ)
    (Q : MvPolynomial (Fin q) ℤ) :
    rename finSumFinEquiv.symm (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.divDiff (Fin.castAdd q i)
        (rename (Fin.castAdd q) G * rename (Fin.natAdd N) Q)) =
      rename (Sum.map (Fin.castAdd q) (Fin.castAdd q))
          (rename finSumFinEquiv.symm (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.divDiff i G)) *
        rename (fun j : Fin q => (Sum.inl (Fin.natAdd N j) : Fin (N + q) ⊕ Fin (N + q))) Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«plainPolynomialPairNumber».«rename_divDiff_castAdd_mul» := P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_rename_divDiff_castAdd_mul_b32b1f32c3ee
