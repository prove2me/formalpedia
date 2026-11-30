-- Prove2me | Theorems.hex_81.hex_1f.Thm_GroundTheory_Global_SUnit_index_range_powMonoidHom
-- name    : GroundTheory.Global.SUnit.index_range_powMonoidHom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T12:55:23.620916+00:00
-- url     : https://prove2.me/theorems/811f0898-dabb-4383-b157-9519a636900f
-- title:
--   SUnit: index range pow Monoid Hom
-- statement:
--   The SUnit construction uses the index range pow Monoid Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/PowerIndex.lean#L112-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/PowerIndex.lean#L112-L122

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_08.hex_b6.Def_GroundTheory_GlobalFields_ExistenceTheorem_PowerIndex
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
open NumberField IsDedekindDomain Module
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
open GroundTheory.Global.SUnit

theorem GroundTheory.Global.SUnit.index_range_powMonoidHom (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] [Finite S] :
    (powMonoidHom n : S.unit K →* S.unit K).range.index =
      n ^ (Fintype.card (InfinitePlace K) + Nat.card S) := by sorry
