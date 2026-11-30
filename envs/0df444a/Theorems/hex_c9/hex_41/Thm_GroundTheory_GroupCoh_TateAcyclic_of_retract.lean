-- Prove2me | Theorems.hex_c9.hex_41.Thm_GroundTheory_GroupCoh_TateAcyclic_of_retract
-- name    : GroundTheory.GroupCoh.TateAcyclic.of_retract
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T06:02:29.171046+00:00
-- url     : https://prove2.me/theorems/c9416746-b2fb-40ec-bedf-129864113cab
-- title:
--   Tate Acyclic: of retract
-- statement:
--   The Tate Acyclic construction uses the of retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/Induced.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/Induced.lean#L14-L19

import Mathlib
import Definitions.hex_fc.hex_c0.Def_GroundTheory_TateCohomology_Induced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits groupCohomology groupHomology Rep
universe u
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

theorem GroundTheory.GroupCoh.TateAcyclic.of_retract {M N : Rep.{u} k G} (i : M ⟶ N) (r : N ⟶ M) (h : i ≫ r = 𝟙 M)
    (hN : TateAcyclic N) : TateAcyclic M := by sorry
