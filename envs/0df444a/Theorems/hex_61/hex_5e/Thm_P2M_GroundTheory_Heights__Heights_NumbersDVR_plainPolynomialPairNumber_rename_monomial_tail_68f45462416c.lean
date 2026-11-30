-- Prove2me | Theorems.hex_61.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_rename_monomial_tail_68f45462416c
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_rename_monomial_tail_68f45462416c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:41:29.452591+00:00
-- url     : https://prove2.me/theorems/615e5401-3d65-52b1-9238-ae754a25a834
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number rename monomial tail 68f45462416c: P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number rename mono
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number rename monomial tail 68f45462416c construction uses the P2 M Ground Theory Heights  Heights Numbers DVR plain Polynomial Pair Number rename monomial tail 68f45462416c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPolyPairNum.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPlainPolyPairNum.lean#L60-L64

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_rename_monomial_tail_68f45462416c {N q : ℕ} (t : Fin q →₀ ℕ) (c : ℤ) :
    rename (fun j : Fin q => (Sum.inl (Fin.natAdd N j) : Fin (N + q) ⊕ Fin (N + q))) (monomial t c) =
      C c * ∏ j : Fin q, X (Sum.inl (Fin.natAdd N j)) ^ t j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«plainPolynomialPairNumber».«rename_monomial_tail» := P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPolynomialPairNumber_rename_monomial_tail_68f45462416c
