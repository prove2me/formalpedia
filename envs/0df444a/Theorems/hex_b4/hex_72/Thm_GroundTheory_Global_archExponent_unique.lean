-- Prove2me | Theorems.hex_b4.hex_72.Thm_GroundTheory_Global_archExponent_unique
-- name    : GroundTheory.Global.archExponent_unique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:02:59.490278+00:00
-- url     : https://prove2.me/theorems/b47215ef-5b6f-52e5-b95e-3b17aac064a8
-- title:
--   Global: arch Exponent unique
-- statement:
--   The Global construction uses the arch Exponent unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L27-L31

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

theorem GroundTheory.Global.archExponent_unique (w : InfinitePlace K) (χ : HeckeCharacter K) {τ : ℝ}
    (h : ∀ t : {x : ℝ // 0 < x}, (χ.toIdele (moduleSection w t) : ℂ) = ((t : ℝ) : ℂ) ^ ((τ : ℂ) * I)) :
    archExponent w χ = τ := by sorry
