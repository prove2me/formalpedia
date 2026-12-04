-- Prove2me | Theorems.hex_57.hex_d4.Thm_GroundTheory_Global_differentiableAt_tateZetaAt
-- name    : GroundTheory.Global.differentiableAt_tateZetaAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:45.576692+00:00
-- url     : https://prove2.me/theorems/57d419fb-0408-54fe-8882-7de84bf9a945
-- title:
--   Global: differentiable At tate Zeta At
-- statement:
--   The Global construction uses the differentiable At tate Zeta At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L287-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L287-L298

import Mathlib
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_02.hex_0e.Def_GroundTheory_GlobalFields_TateThesis_TateMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory Complex
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
variable {χ : HeckeCharacter K} {τ : ℝ}
  (hτ : ∀ x : IdeleGroup K, (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I))
include hτ

theorem GroundTheory.Global.differentiableAt_tateZetaAt (w : InfinitePlace K) {F : 𝔸[K] → ℂ}
    (hF : F ∈ schwartzBruhat K) {s : ℂ} (hs₀ : s ≠ -((τ : ℂ) * I)) (hs₁ : s ≠ 1 - (τ : ℂ) * I) :
    DifferentiableAt ℂ (tateZetaAt w F χ) s := by sorry
