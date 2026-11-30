-- Prove2me | Theorems.hex_ce.hex_d0.Thm_GroundTheory_Global_IdeleGroup_infiniteEmbedAbove_smul
-- name    : GroundTheory.Global.IdeleGroup.infiniteEmbedAbove_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:06:24.725041+00:00
-- url     : https://prove2.me/theorems/ced0d83e-4ba1-52a5-a6f3-d19edbd58b0a
-- title:
--   Idele Group: infinite Embed Above smul
-- statement:
--   The Idele Group construction uses the infinite Embed Above smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/InfinitePlaces.lean#L153-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/InfinitePlaces.lean#L153-L166

import Mathlib
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : InfinitePlace K)

theorem GroundTheory.Global.IdeleGroup.infiniteEmbedAbove_smul (σ : L ≃ₐ[K] L) (y : (w : v.placesOver L) → (w.1.Completion)ˣ) :
    infiniteEmbedAbove v (σ • y) = σ • infiniteEmbedAbove v y := by sorry
