-- Prove2me | Theorems.hex_96.hex_4f.Thm_LateralTheory_CohomologicalPurity_Cl_unit_B
-- name    : LateralTheory.CohomologicalPurity.Cl.unit_B
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:28:27.597134+00:00
-- url     : https://prove2.me/theorems/964f155d-cdfe-566f-9bd8-7b5f6daa0db5
-- title:
--   Cl: unit B
-- statement:
--   The Cl construction uses the unit B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafClCut.lean#L128-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafClCut.lean#L128-L130

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
attribute [instance] Frame.cr

theorem LateralTheory.CohomologicalPurity.Cl.unit_B {X : Scheme.{0}} {q : ℕ} (hq : IsUnit (q : Γ(X, ⊤))) {B : Type} [CommRing B]
    (w : Spec (CommRingCat.of B) ⟶ X) : IsUnit (q : B) := by sorry
