-- Prove2me | Theorems.hex_5c.hex_a6.Thm_PositivityTheory_ThKF0_slice_ode
-- name    : PositivityTheory.ThKF0.slice_ode
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:15:37.392765+00:00
-- url     : https://prove2.me/theorems/5ca69be2-9929-5e09-95e3-fc7f16f33f34
-- title:
--   Th KF0: slice ode
-- statement:
--   The Th KF0 construction uses the slice ode property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ExistsGaussBox.lean#L78-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ExistsGaussBox.lean#L78-L93

import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Definitions.hex_1e.hex_be.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_NormIteratedFDerivIdLeOneAdd
import Definitions.hex_8f.hex_6e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsGaussBox
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt Lib
variable {A κ κ₀ κ₁ : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [Fintype κ] [Fintype κ₀] [Fintype κ₁] (ε : κ ≃ κ₀ ⊕ κ₁)
omit [Fintype κ₀] [Fintype κ₁]

theorem PositivityTheory.ThKF0.slice_ode (f : 𝓢(κ → A, ℂ)) (a : κ₀ → A) (l : ℝ)
    (h : ∀ (t : ℝ) y, fderiv ℝ f (glue ε (t • a) y) (glue ε a 0) = -(2 * t * l) * f (glue ε (t • a) y)) (y : κ₁ → A) :
    f (glue ε a y) = Complex.exp (-l) * f (glue ε 0 y) := by sorry
