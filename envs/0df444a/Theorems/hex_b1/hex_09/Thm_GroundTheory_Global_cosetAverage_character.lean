-- Prove2me | Theorems.hex_b1.hex_09.Thm_GroundTheory_Global_cosetAverage_character
-- name    : GroundTheory.Global.cosetAverage_character
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:51:11.531289+00:00
-- url     : https://prove2.me/theorems/b109697f-dbf2-5e41-a42d-bf76058a6e6f
-- title:
--   Global: coset Average character
-- statement:
--   The Global construction uses the coset Average character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/OneDimL.lean#L18-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/OneDimL.lean#L18-L38

import Mathlib
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_4e.hex_9b.Def_GroundTheory_GlobalFields_Artin_SeriesEuler
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
noncomputable section
variable {G : Type*} [Group G]
open Classical

theorem GroundTheory.Global.cosetAverage_character (I : Subgroup G) [Finite I] (χ : G →* ℂˣ) (g : G) :
    cosetAverage I (fun x ↦ (χ x : ℂ)) g = if ∀ i ∈ I, χ i = 1 then (χ g : ℂ) else 0 := by sorry
