-- Prove2me | Theorems.hex_7b.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_rename_divDiff_add_b9d09588977f
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_rename_divDiff_add_b9d09588977f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:41:08.275578+00:00
-- url     : https://prove2.me/theorems/7bb689ea-298f-5770-86de-06348233328e
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number rename div Diff add b9d09588977f: P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number rename div D
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number rename div Diff add b9d09588977f construction uses the P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number rename div Diff add b9d09588977f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPolyPairNum.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPolyPairNum.lean#L17-L26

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_rename_divDiff_add_b9d09588977f {r : ℕ} (l : Fin r) (A B : MvPolynomial (Fin r) ℤ) :
    rename finSumFinEquiv.symm (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.divDiff l (A + B)) =
      rename finSumFinEquiv.symm (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.divDiff l A) +
        rename finSumFinEquiv.symm (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.divDiff l B) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«plainPolynomialPairNumber».«rename_divDiff_add» := P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_rename_divDiff_add_b9d09588977f
