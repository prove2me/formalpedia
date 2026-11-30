-- Prove2me | Theorems.hex_7c.hex_ba.Thm_GroundTheory_Global_IdeleGroup_finiteProjAbove_infiniteEmbedAbove
-- name    : GroundTheory.Global.IdeleGroup.finiteProjAbove_infiniteEmbedAbove
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:06:56.03067+00:00
-- url     : https://prove2.me/theorems/7cba80d0-815d-54a4-ab94-c0fdf4852817
-- title:
--   Idele Group: finite Proj Above infinite Embed Above
-- statement:
--   The Idele Group construction uses the finite Proj Above infinite Embed Above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/InfinitePlaces.lean#L184-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/InfinitePlaces.lean#L184-L187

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
omit [NumberField K]

theorem GroundTheory.Global.IdeleGroup.finiteProjAbove_infiniteEmbedAbove (v' : HeightOneSpectrum (𝓞 K))
    (y : (w : v.placesOver L) → (w.1.Completion)ˣ) :
    finiteProjAbove v' (infiniteEmbedAbove v y) = 1 := by sorry
