-- Prove2me | Theorems.hex_a5.hex_ac.Thm_PositivityTheory_Mix_Real_tr_cmp
-- name    : PositivityTheory.Mix.Real.tr_cmp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:39:41.330405+00:00
-- url     : https://prove2.me/theorems/a5acdfc9-f1dc-56bd-b4a5-98904033c348
-- title:
--   Real: tr cmp
-- statement:
--   The Real construction uses the tr cmp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/MCReal.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/MCReal.lean#L42-L46

import Definitions.hex_92.hex_de.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_RealSt
import Definitions.hex_67.hex_23.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MCReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Mix PositivityTheory.Mix.Real
open SchwartzMap MeasureTheory FourierTransform
open scoped RealInnerProductSpace
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem PositivityTheory.Mix.Real.tr_cmp {β : X → X → ℝ} {β' : Y → Y → ℝ} (A : X ≃L[ℝ] Y) (B : X → Y) (h : ∀ x y, β' (A x) (B y) = β x y) {w : X × X}
    {f g : 𝓢(X, ℂ)} (H : Tr β w f g) : Tr β' (A w.1, B w.2) (cmp A f) (cmp A g) := by sorry
