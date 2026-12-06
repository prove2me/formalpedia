-- Prove2me | Theorems.hex_60.hex_f3.Thm_GroundTheory_Global_isOpen_ker_localSymbol
-- name    : GroundTheory.Global.isOpen_ker_localSymbol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:47:51.971683+00:00
-- url     : https://prove2.me/theorems/60f3fd7c-0026-507d-9990-e4affbfbf348
-- title:
--   Global: is Open ker local Symbol
-- statement:
--   The Global construction uses the is Open ker local Symbol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/ConductorLocal.lean#L90-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/ConductorLocal.lean#L90-L94

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_23.hex_d0.Def_GroundTheory_GlobalFields_TateThesis_LocalConductor
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup SemiLocal WithZero Function Topology Filter
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  [IsMulCommutative (L ≃ₐ[K] L)]

theorem GroundTheory.Global.isOpen_ker_localSymbol (v : HeightOneSpectrum (𝓞 K)) :
    IsOpen ((localSymbol L v).ker : Set (v.adicCompletion K)ˣ) := by sorry
