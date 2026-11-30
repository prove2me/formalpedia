-- Prove2me | Theorems.hex_8a.hex_4e.Thm_LateralTheory_E_LeafCoordsPointResPf_span_one_tmul_of
-- name    : LateralTheory.E.LeafCoordsPointResPf.span_one_tmul_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:08:18.399734+00:00
-- url     : https://prove2.me/theorems/8a4ec339-2f69-5014-b9d6-e0ac8ccd60d1
-- title:
--   Leaf Coords Point Res Pf: span one tmul of
-- statement:
--   The Leaf Coords Point Res Pf construction uses the span one tmul of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfY.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfY.lean#L8-L21

import Definitions.hex_35.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfNu
import Definitions.hex_f7.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct

theorem LateralTheory.E.LeafCoordsPointResPf.span_one_tmul_of {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] (P : Ideal B) [P.IsPrime]
    (S : Set M) (hS : Submodule.span B S = ⊤) :
    Submodule.span P.ResidueField ((fun m => (1 : P.ResidueField) ⊗ₜ[B] m) '' S) = ⊤ := by sorry
