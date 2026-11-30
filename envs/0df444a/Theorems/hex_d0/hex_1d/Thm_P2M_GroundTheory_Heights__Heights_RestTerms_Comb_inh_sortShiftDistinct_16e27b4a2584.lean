-- Prove2me | Theorems.hex_d0.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Comb_inh_sortShiftDistinct_16e27b4a2584
-- name    : P2M_GroundTheory_Heights__Heights_RestTerms_Comb_inh_sortShiftDistinct_16e27b4a2584
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T13:34:41.94574+00:00
-- url     : https://prove2.me/theorems/d01dc6a0-5960-58aa-9b2d-ba76d2b6f208
-- title:
--   P2 M Ground Theory Heights  Heights Rest Terms Comb inh sort Shift Distinct 16e27b4a2584: P2 M Ground Theory Heights  Heights Rest Terms Comb inh sort Shift Distinct 16e27b4a2584
-- statement:
--   The P2 M Ground Theory Heights  Heights Rest Terms Comb inh sort Shift Distinct 16e27b4a2584 construction uses the P2 M Ground Theory Heights  Heights Rest Terms Comb inh sort Shift Distinct 16e27b4a2584 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/InhabitantsComb.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/InhabitantsComb.lean#L50-L54

import Mathlib
import Definitions.hex_bd.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsComb
import Definitions.hex_b0.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_InhabitantsComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.RestTerms
open MvPolynomial Finset Equiv Comb
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_RestTerms_Comb_inh_sortShiftDistinct_16e27b4a2584 :
    Function.Injective (![3, 1] : Fin 2 → ℕ) ∧ 1 ≤ 1 ∧ (0 : Fin 2) ≠ 1 ∧
      1 ≤ (![3, 1] : Fin 2 → ℕ) 0 ∧ 1 ≤ (![3, 1] : Fin 2 → ℕ) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RestTerms».«Comb».«inh_sortShiftDistinct» := P2M_GroundTheory_Heights__Heights_RestTerms_Comb_inh_sortShiftDistinct_16e27b4a2584
