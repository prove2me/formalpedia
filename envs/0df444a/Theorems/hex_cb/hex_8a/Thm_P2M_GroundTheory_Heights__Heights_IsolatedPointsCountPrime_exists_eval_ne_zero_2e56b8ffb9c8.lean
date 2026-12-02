-- Prove2me | Theorems.hex_cb.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IsolatedPointsCountPrime_exists_eval_ne_zero_2e56b8ffb9c8
-- name    : P2M_GroundTheory_Heights__Heights_IsolatedPointsCountPrime_exists_eval_ne_zero_2e56b8ffb9c8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:44:30.221229+00:00
-- url     : https://prove2.me/theorems/cb8a7769-23a4-575d-a523-82dcb7baf98d
-- title:
--   P2 M Ground Theory Heights  Heights Isolated Points Count Prime exists eval ne zero 2e56b8ffb9c8: P2 M Ground Theory Heights  Heights Isolated Points Count Prime exists eval ne zero 2e56b8ffb9c8
-- statement:
--   The P2 M Ground Theory Heights  Heights Isolated Points Count Prime exists eval ne zero 2e56b8ffb9c8 construction uses the P2 M Ground Theory Heights  Heights Isolated Points Count Prime exists eval ne zero 2e56b8ffb9c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PIsolatedPointsCountPrime.lean#L40-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PIsolatedPointsCountPrime.lean#L40-L51

import Mathlib
import Definitions.hex_81.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedPointsCountPrime
import Definitions.hex_36.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedFibreOpenPoly
import Definitions.hex_64.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StDominantFibreBound
import Definitions.hex_f5.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StImageDimLe
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_a4.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PIsolatedPointsCountPrime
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
open MvPolynomial Topology ComplexSets
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_IsolatedPointsCountPrime_exists_eval_ne_zero_2e56b8ffb9c8 {d : ℕ} {Δ : MvPolynomial (Fin d) ℂ} (hΔ : Δ ≠ 0)
    {w : Fin d → ℂ} {S : Set (Fin d → ℂ)} (hS : S ∈ 𝓝 w) : ∃ w' ∈ S, eval w' Δ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IsolatedPointsCountPrime».«exists_eval_ne_zero» := P2M_GroundTheory_Heights__Heights_IsolatedPointsCountPrime_exists_eval_ne_zero_2e56b8ffb9c8
