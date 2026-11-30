-- Prove2me | Theorems.hex_d8.hex_2e.Thm_LateralTheory_CohomologicalPurity_pull_inv_hom
-- name    : LateralTheory.CohomologicalPurity.pull_inv_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:42:58.147047+00:00
-- url     : https://prove2.me/theorems/d82efdb6-0365-5d64-9ff0-cf4d147c292e
-- title:
--   Cohomological Purity: pull inv hom
-- statement:
--   The Cohomological Purity construction uses the pull inv hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L173-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L173-L175

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.pull_inv_hom (q : ℕ) (n i : ℤ) {X Y : Scheme.{0}} (e : X ≅ Y) (y : Ht q (sch.obj Y) n i) :
    pull _ (sch.map e.inv) (tw q i) n (pull _ (sch.map e.hom) (tw q i) n y) = y := by sorry
