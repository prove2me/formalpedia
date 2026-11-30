-- Prove2me | Theorems.hex_9c.hex_7f.Thm_P2M_LateralTheory_CohomologicalPurity_Bd_pb___bf516b2d9ea0
-- name    : P2M_LateralTheory_CohomologicalPurity_Bd_pb___bf516b2d9ea0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:05.104022+00:00
-- url     : https://prove2.me/theorems/9c7f17c5-f272-52ef-b586-d2fc312430ed
-- title:
--   P2 M Lateral Theory Cohomological Purity Bd pb   bf516b2d9ea0: P2 M Lateral Theory Cohomological Purity Bd pb   bf516b2d9ea0
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Bd pb   bf516b2d9ea0 construction uses the P2 M Lateral Theory Cohomological Purity Bd pb   bf516b2d9ea0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDeltaPf.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDeltaPf.lean#L11-L12

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_f4.hex_e1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDeltaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
variable {R : Type} [CommRing R] {A B D : Cx R} {i : A ⟶ B} {l r : B ⟶ D} {I : Cx R}

theorem P2M_LateralTheory_CohomologicalPurity_Bd_pb___bf516b2d9ea0 (f : A ⟶ B) {n m : ℤ} (c : Cochain B I n) : pb f (δ n m c) = δ n m (pb f c) := by sorry

alias «LateralTheory».«CohomologicalPurity».«Bd».«pb_δ» := P2M_LateralTheory_CohomologicalPurity_Bd_pb___bf516b2d9ea0
