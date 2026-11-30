-- Prove2me | Theorems.hex_57.hex_ad.Thm_GroundTheory_Global_HeckeCharacter_infiniteWeight_of_isReal
-- name    : GroundTheory.Global.HeckeCharacter.infiniteWeight_of_isReal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T08:15:29.529927+00:00
-- url     : https://prove2.me/theorems/57adae57-f7ed-4277-9f49-2bd30c9e7b6c
-- title:
--   Hecke Character: infinite Weight of is Real
-- statement:
--   The Hecke Character construction uses the infinite Weight of is Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsArch.lean#L199-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsArch.lean#L199-L201

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_86.hex_26.Def_GroundTheory_GlobalFields_TateThesis_Gaussian
import Definitions.hex_2c.hex_61.Def_GroundTheory_GlobalFields_TateThesis_GaussianComplex
import Definitions.hex_28.hex_c9.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsArch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace InfinitePlace.Completion MeasureTheory Complex ComplexConjugate
open scoped Real
open GroundTheory GroundTheory.Global
noncomputable section
open GroundTheory.Global.HeckeCharacter
variable {K : Type*} [Field K] [NumberField K] (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.infiniteWeight_of_isReal {w : InfinitePlace K} (hw : w.IsReal) :
    0 ≤ χ.infiniteWeight w ∧ χ.infiniteWeight w < 2 := by sorry
