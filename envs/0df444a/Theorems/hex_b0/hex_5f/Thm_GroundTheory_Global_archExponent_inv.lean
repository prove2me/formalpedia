-- Prove2me | Theorems.hex_b0.hex_5f.Thm_GroundTheory_Global_archExponent_inv
-- name    : GroundTheory.Global.archExponent_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:55:23.375428+00:00
-- url     : https://prove2.me/theorems/b05fe7e1-f021-582b-b299-b086dba3fb3e
-- title:
--   Global: arch Exponent inv
-- statement:
--   The Global construction uses the arch Exponent inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateMain.lean#L33-L38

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

theorem GroundTheory.Global.archExponent_inv (w : InfinitePlace K) (χ : HeckeCharacter K) :
    archExponent w χ⁻¹ = -archExponent w χ := by sorry
