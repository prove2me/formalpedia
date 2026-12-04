-- Prove2me | Theorems.hex_b6.hex_85.Thm_GroundTheory_Global_thetaConstant_eq_volume
-- name    : GroundTheory.Global.thetaConstant_eq_volume
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:56:41.877574+00:00
-- url     : https://prove2.me/theorems/b685ca58-2f59-5bb8-a37a-b88c19eacb67
-- title:
--   Global: theta Constant eq volume
-- statement:
--   The Global construction uses the theta Constant eq volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L253-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L253-L256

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

theorem GroundTheory.Global.thetaConstant_eq_volume {χ : HeckeCharacter K}
    (hχ : ∀ v : normOneSubgroup K, χ.toIdele (v : IdeleGroup K) = 1) (F : 𝔸[K] → ℂ) :
    thetaConstant F χ = ((normOneClassMeasure K Set.univ).toReal : ℂ) * F 0 := by sorry
