-- Prove2me | Theorems.hex_8d.hex_cb.Thm_GlobalTheory_UnfoldOrbits_setIntegral_smul_set
-- name    : GlobalTheory.UnfoldOrbits.setIntegral_smul_set
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:50:18.74077+00:00
-- url     : https://prove2.me/theorems/8dcb7c1e-3f67-4ea3-8c6b-6355a9d245e4
-- title:
--   Unfold Orbits: set Integral smul set
-- statement:
--   The Unfold Orbits construction uses the set Integral smul set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldIntegralFundamentalDomain.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldIntegralFundamentalDomain.lean#L8-L12

import Mathlib
import Definitions.hex_c0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldIntegralFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory GlobalTheory.UnfoldOrbits
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.UnfoldOrbits.setIntegral_smul_set (μ : Measure G) [μ.IsMulLeftInvariant] (a : G) (s : Set G) (h : G → ℂ) :
    ∫ x in a • s, h x ∂μ = ∫ x in s, h (a * x) ∂μ := by sorry
