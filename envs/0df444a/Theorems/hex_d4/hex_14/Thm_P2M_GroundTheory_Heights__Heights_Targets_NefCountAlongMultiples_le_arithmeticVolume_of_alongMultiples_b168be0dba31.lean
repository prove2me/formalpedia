-- Prove2me | Theorems.hex_d4.hex_14.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_le_arithmeticVolume_of_alongMultiples_b168be0dba31
-- name    : P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_le_arithmeticVolume_of_alongMultiples_b168be0dba31
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:18:58.619775+00:00
-- url     : https://prove2.me/theorems/d414b224-76f4-5f66-99b8-de59638a5128
-- title:
--   P2 M Ground Theory Heights  Heights Targets Nef Count Along Multiples le arithmetic Volume of along Multiples b168be0dba31: P2 M Ground Theory Heights  Heights Targets Nef Count Along Multiples le ari
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Nef Count Along Multiples le arithmetic Volume of along Multiples b168be0dba31 construction uses the P2 M Ground Theory Heights  Heights Targets Nef Count Along Multiples le arithmetic Volume of along Multiples b168be0dba31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNefCountAlongMultiples.lean#L177-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNefCountAlongMultiples.lean#L177-L202

import Mathlib
import Definitions.hex_6c.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountAlongMultiples
import Definitions.hex_46.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiples
import Definitions.hex_31.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountDimZero
import Definitions.hex_2b.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegGeomDeg
import Definitions.hex_9b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Definitions.hex_96.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CoeffLeOfEvalLeMul
import Definitions.hex_9f.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountAlongMultiples
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.NefCountAlongMultiples

theorem P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_le_arithmeticVolume_of_alongMultiples_b168be0dba31 {Ω : Type} [Field Ω] {Pr : ℕ → Ω → Prop} {La : ℕ → AddSubgroup Ω} {D : ℕ}
    {T Cp : ℝ} (hC : ∀ τ, smallSectionCount Pr La τ ≤ Cp * ((τ : ℝ) + 1) ^ (D + 1))
    (h : ∀ ε : ℝ, 0 < ε → ∃ a : ℕ, 1 ≤ a ∧ ∀ᶠ k : ℕ in atTop,
      (T - ε) * (((a * k : ℕ) : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) ≤ smallSectionCount Pr La (a * k)) :
    T ≤ arVolP Pr La 1 D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«NefCountAlongMultiples».«le_arithmeticVolume_of_alongMultiples» := P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_le_arithmeticVolume_of_alongMultiples_b168be0dba31
