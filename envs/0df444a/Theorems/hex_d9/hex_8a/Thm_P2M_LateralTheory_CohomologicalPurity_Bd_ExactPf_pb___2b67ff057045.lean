-- Prove2me | Theorems.hex_d9.hex_8a.Thm_P2M_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb___2b67ff057045
-- name    : P2M_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb___2b67ff057045
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:00.051057+00:00
-- url     : https://prove2.me/theorems/d98a58cd-0756-43ef-b34f-4fb111b88d24
-- title:
--   P2 M Lateral Theory Cohomological Purity Bd Exact Pf pb   2b67ff057045: P2 M Lateral Theory Cohomological Purity Bd Exact Pf pb   2b67ff057045
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Bd Exact Pf pb   2b67ff057045 construction uses the P2 M Lateral Theory Cohomological Purity Bd Exact Pf pb   2b67ff057045 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L10-L11

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd LateralTheory.CohomologicalPurity.Bd.ExactPf
variable {R : Type} [CommRing R] {A B D I : Cx R}

theorem P2M_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb___2b67ff057045 (f : A ⟶ B) {n m : ℤ} (c : Cochain B I n) : δ n m (pb f c) = pb f (δ n m c) := by sorry

alias «LateralTheory».«CohomologicalPurity».«Bd».«ExactPf».«pb_δ» := P2M_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb___2b67ff057045
