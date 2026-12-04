-- Prove2me | Theorems.hex_6a.hex_b7.Thm_GroundTheory_Global_HeckeCharacter_continuation_ne_zero_of_one_le_re
-- name    : GroundTheory.Global.HeckeCharacter.continuation_ne_zero_of_one_le_re
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:55:02.618658+00:00
-- url     : https://prove2.me/theorems/6ab76843-3d2f-5f0a-ad47-5ff66c2a9537
-- title:
--   Hecke Character: continuation ne zero of one le re
-- statement:
--   The Hecke Character construction uses the continuation ne zero of one le re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Nonvanishing.lean#L193-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Nonvanishing.lean#L193-L207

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

theorem GroundTheory.Global.HeckeCharacter.continuation_ne_zero_of_one_le_re
    (hχ : ¬ ∃ τ : ℝ, ∀ x : IdeleGroup K,
      (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I))
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hGL : ∀ s : ℂ, 1 < s.re → G s = χ.LFunction s)
    {s : ℂ} (hs : 1 ≤ s.re) : G s ≠ 0 := by sorry
