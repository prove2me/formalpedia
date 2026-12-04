-- Prove2me | Theorems.hex_8f.hex_7d.Thm_GlobalTheory_PsCo_PcdSFB_blow_bound
-- name    : GlobalTheory.PsCo.PcdSFB.blow_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:48:00.599578+00:00
-- url     : https://prove2.me/theorems/8f7defd1-0729-50d2-bc08-2af5640ba074
-- title:
--   Pcd SFB: blow bound
-- statement:
--   The Pcd SFB construction uses the blow bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean#L71-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean#L71-L125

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

theorem GlobalTheory.PsCo.PcdSFB.blow_bound {ι : Type} [Fintype ι] (β : (ι → ℂ) → (ι → ℂ)) (d : ι → ℂ) (L : (ι → ℂ) →L[ℝ] (ι → ℂ))
    (hd : ∀ x, d x ≠ 0) (hL : ∀ w x, L w x = d x * w x) (hβ0 : β 0 = 0) (hβd : HasFDerivAt β L 0)
    (hprop : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ B, ∑ x, ‖β B x‖ ^ 2 ≤ η → ‖B‖ ≤ δ) :
    ∃ C T : ℝ, 0 < T ∧ ∀ t, T ≤ t → ∀ B, t * ∑ x, ‖β B x‖ ^ 2 < 1 → ‖B‖ ≤ C / Real.sqrt t := by sorry
