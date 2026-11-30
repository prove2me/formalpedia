-- Prove2me | Theorems.hex_64.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_term_head_4be1722608ec
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_term_head_4be1722608ec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:49:27.765423+00:00
-- url     : https://prove2.me/theorems/648f5516-7fa3-569b-a845-6ed73618a80b
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent term head 4be1722608ec: P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent term head 4be1722608
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent term head 4be1722608ec construction uses the P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent term head 4be1722608ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFurtherTermIndep.lean#L19-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFurtherTermIndep.lean#L19-L49

import Mathlib
import Definitions.hex_5a.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisFurther
import Definitions.hex_50.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreMore
import Definitions.hex_24.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_FullFlag
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Definitions.hex_03.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSymmRelabel
import Definitions.hex_66.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFurtherTermIndep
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
open GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
open plainPairNumber (term rename_divDiff_eq_sum)

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_term_head_4be1722608ec {N r : ℕ} (l : Fin r) (α : Fin N →₀ ℕ) (β : Fin r →₀ ℕ) (ν : Fin (N + r) →₀ ℕ)
    (hc : ∀ j, ν (Fin.castAdd r j) = α j) (hn : ∀ j, ν (Fin.natAdd N j) = β j) :
    term (Fin.natAdd N l) ν =
      (∏ j : Fin N, X (Sum.inr (Fin.castAdd r j)) ^ α j) *
        rename (Sum.map (Fin.natAdd N) (Fin.natAdd N)) (term l β) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«flagFurtherTerm_independent».«term_head» := P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_term_head_4be1722608ec
