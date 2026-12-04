-- Prove2me | Theorems.hex_4b.hex_a1.Thm_GroundTheory_Global_HeckeCharacter_continuation_ne_zero_of_not_sq
-- name    : GroundTheory.Global.HeckeCharacter.continuation_ne_zero_of_not_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:38.434709+00:00
-- url     : https://prove2.me/theorems/4ba1a288-9523-5328-b878-eefa83ceb885
-- title:
--   Hecke Character: continuation ne zero of not sq
-- statement:
--   The Hecke Character construction uses the continuation ne zero of not sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Nonvanishing.lean#L44-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Nonvanishing.lean#L44-L137

import Mathlib
import Definitions.hex_1d.hex_20.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingLandau
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Complex Topology Filter Asymptotics
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.continuation_ne_zero_of_not_sq (t : ℝ)
    (hsq : ¬ ∀ x : IdeleGroup K,
      ((χ.toIdele x : ℂ) * ((ideleModule K x : ℝ) : ℂ) ^ ((t : ℂ) * I)) ^ 2 = 1)
    {g : ℂ → ℂ} (hg : DifferentiableAt ℂ g (1 + t * I))
    (hgL : ∀ᶠ s in 𝓝 (1 + t * I), 1 < s.re → g s = χ.LFunction s) :
    g (1 + t * I) ≠ 0 := by sorry
