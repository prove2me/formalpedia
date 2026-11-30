-- Prove2me | Theorems.hex_a2.hex_5a.Thm_LateralTheory_CohomologicalPurity_cokPO_iso
-- name    : LateralTheory.CohomologicalPurity.cokPO_iso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:49:56.715889+00:00
-- url     : https://prove2.me/theorems/a25a59b9-8945-520c-94a5-945b1477e073
-- title:
--   Cohomological Purity: cok PO iso
-- statement:
--   The Cohomological Purity construction uses the cok PO iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcDegPf.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcDegPf.lean#L11-L19

import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
import Definitions.hex_d8.hex_3d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcDegPf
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
open LateralTheory LateralTheory.CohomologicalPurity
variable {C : Type*} [Category C] [Abelian C]

theorem LateralTheory.CohomologicalPurity.cokPO_iso {A B Q : C} (f : A ⟶ B) (l r : B ⟶ Q) (h : IsPushout f f l r) :
    IsIso (cokernel.map f r f l h.w) := by sorry
