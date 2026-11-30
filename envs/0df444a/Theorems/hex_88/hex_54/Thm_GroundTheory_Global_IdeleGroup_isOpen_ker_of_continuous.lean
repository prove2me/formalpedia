-- Prove2me | Theorems.hex_88.hex_54.Thm_GroundTheory_Global_IdeleGroup_isOpen_ker_of_continuous
-- name    : GroundTheory.Global.IdeleGroup.isOpen_ker_of_continuous
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T12:59:29.419516+00:00
-- url     : https://prove2.me/theorems/88543c88-bca4-57ef-a1ac-fd3760f95075
-- title:
--   Idele Group: is Open ker of continuous
-- statement:
--   The Idele Group construction uses the is Open ker of continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Conductor.lean#L172-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Conductor.lean#L172-L177

import Mathlib
import Definitions.hex_1c.hex_76.Def_GroundTheory_GlobalFields_IdeleGroups_InfiniteProjInfiniteEmbeddingOfNe
import Definitions.hex_a0.hex_40.Def_GroundTheory_GlobalFields_IdeleGroups_Restricted
import Definitions.hex_23.hex_d0.Def_GroundTheory_GlobalFields_TateThesis_LocalConductor
import Definitions.hex_d1.hex_29.Def_GroundTheory_GlobalFields_TateThesis_Conductor
import Theorems.hex_48.hex_b4.Thm_GroundTheory_Global_isOpen_ker_of_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter NumberField IsDedekindDomain Function
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory GroundTheory.Global
noncomputable section
open GroundTheory.Global.IdeleGroup
variable {K : Type*} [Field K] [NumberField K]
variable {H : Type*} [Group H] [TopologicalSpace H]

theorem GroundTheory.Global.IdeleGroup.isOpen_ker_of_continuous (hH : NoSmallSubgroups H) (χ : (FiniteAdeleRing (𝓞 K) K)ˣ →* H)
    (hχ : Continuous χ) : IsOpen (χ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by sorry
