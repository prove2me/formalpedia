-- Prove2me | Theorems.hex_d9.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_mul_mem_chartLat_d6a759c69cf4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_mul_mem_chartLat_d6a759c69cf4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:28:22.131312+00:00
-- url     : https://prove2.me/theorems/d9d59572-e9ef-589e-b95f-d3b9a1b36877
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist mul mem chart Lat d6a759c69cf4: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist mul mem chart Lat d6a759c69cf4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist mul mem chart Lat d6a759c69cf4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Twist mul mem chart Lat d6a759c69cf4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallGenTwist.lean#L34-L45

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
import Definitions.hex_90.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallGenTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBoundedMul
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenTwist
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_mul_mem_chartLat_d6a759c69cf4 (y : (Σ k, ι k) → Ω) {a b : K → ℤ} {s t : Ω} (hs : s ∈ chartLat y a 1)
    (ht : t ∈ chartLat y b 1) : s * t ∈ chartLat y (a + b) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallGenTwist».«mul_mem_chartLat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_mul_mem_chartLat_d6a759c69cf4
