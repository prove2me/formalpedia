-- Prove2me | Theorems.hex_58.hex_b7.Thm_LateralTheory_CohomologicalPurity_Thom_Vec_hom_subsingleton
-- name    : LateralTheory.CohomologicalPurity.Thom.Vec.hom_subsingleton
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:43:22.587748+00:00
-- url     : https://prove2.me/theorems/58b746f5-fafc-536a-9789-39b6ae6e4850
-- title:
--   Vec: hom subsingleton
-- statement:
--   The Vec construction uses the hom subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTailRepPf.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTailRepPf.lean#L8-L26

import Definitions.hex_0e.hex_15.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailPf
import Definitions.hex_bb.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRepPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.Vec.hom_subsingleton (N k : ℕ) (U : Scheme.{0}) (v w : Vec N k U) : Subsingleton (v ⟶ w) := by sorry
