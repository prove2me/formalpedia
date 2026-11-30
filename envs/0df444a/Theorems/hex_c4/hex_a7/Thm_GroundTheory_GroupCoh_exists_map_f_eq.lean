-- Prove2me | Theorems.hex_c4.hex_a7.Thm_GroundTheory_GroupCoh_exists_map_f_eq
-- name    : GroundTheory.GroupCoh.exists_map_f_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T06:15:23.256806+00:00
-- url     : https://prove2.me/theorems/c4a7c24d-82cd-5d35-b9ce-924d9f94128f
-- title:
--   Group Coh: exists map f eq
-- statement:
--   The Group Coh construction uses the exists map f eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/SplittingCohTrivial.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/SplittingCohTrivial.lean#L39-L41

import Mathlib
import Definitions.hex_17.hex_fe.Def_GroundTheory_TateCohomology_SplittingModule
import Definitions.hex_3f.hex_eb.Def_GroundTheory_TateCohomology_CohTrivial
import Definitions.hex_da.hex_64.Def_GroundTheory_TateCohomology_ResCores
import Definitions.hex_d2.hex_36.Def_GroundTheory_TateCohomology_SplittingCohTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory Limits groupCohomology Rep
open GroundTheory GroundTheory.GroupCoh
universe u
variable {k H : Type u} [CommRing k] [Group H] {X : ShortComplex (Rep.{u} k H)} (hX : X.ShortExact)
include hX

theorem GroundTheory.GroupCoh.exists_map_f_eq (n : ℕ) (x : groupCohomology X.X₂ n)
    (hx : map (MonoidHom.id H) X.g n x = 0) : ∃ w, map (MonoidHom.id H) X.f n w = x := by sorry
