-- Prove2me | Theorems.hex_72.hex_e9.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb_add
-- name    : LateralTheory.CohomologicalPurity.Bd.ExactPf.pb_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:29.325548+00:00
-- url     : https://prove2.me/theorems/72e9d5cc-14c5-564f-a77d-aa9e8b982bb2
-- title:
--   Exact Pf: pb add
-- statement:
--   The Exact Pf construction uses the pb add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L16-L17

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

theorem LateralTheory.CohomologicalPurity.Bd.ExactPf.pb_add (f : A ⟶ B) {n : ℤ} (c c' : Cochain B I n) : pb f (c + c') = pb f c + pb f c' := by sorry
