-- Prove2me | Theorems.hex_71.hex_f5.Thm_GlobalTheory_PsCo_PcdSFB_blow_pt
-- name    : GlobalTheory.PsCo.PcdSFB.blow_pt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:48:03.872554+00:00
-- url     : https://prove2.me/theorems/71f5fb89-6cd0-5aee-acdf-39347554392b
-- title:
--   Pcd SFB: blow pt
-- statement:
--   The Pcd SFB construction uses the blow pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean#L53-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean#L53-L69

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_9c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdSFB

theorem GlobalTheory.PsCo.PcdSFB.blow_pt {ι : Type} [Fintype ι] (β : (ι → ℂ) → (ι → ℂ)) (L : (ι → ℂ) →L[ℝ] (ι → ℂ))
    (hβ0 : β 0 = 0) (hβd : HasFDerivAt β L 0) (w : ι → ℂ) :
    Tendsto (fun t : ℝ => t * ∑ x, ‖β ((Real.sqrt t)⁻¹ • w) x‖ ^ 2) atTop (𝓝 (∑ x, ‖L w x‖ ^ 2)) := by sorry
