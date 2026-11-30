-- Prove2me | Theorems.hex_6e.hex_67.Thm_LateralTheory_E_LeafCoordsPointResPf_span_one_tmul
-- name    : LateralTheory.E.LeafCoordsPointResPf.span_one_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:00:09.289401+00:00
-- url     : https://prove2.me/theorems/6e677908-209c-5e0e-a57b-a9fccebef3b1
-- title:
--   Leaf Coords Point Res Pf: span one tmul
-- statement:
--   The Leaf Coords Point Res Pf construction uses the span one tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPf.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPf.lean#L51-L59

import Definitions.hex_d7.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPf
import Definitions.hex_d0.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPf
import Theorems.hex_7d.hex_5b.Thm_GlobalTheory_SS_DefectZero_span_one_tmul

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

theorem LateralTheory.E.LeafCoordsPointResPf.span_one_tmul {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] (P : Ideal B) [P.IsPrime] :
    Submodule.span P.ResidueField (Set.range fun m : M => (1 : P.ResidueField) ⊗ₜ[B] m) = ⊤ := by sorry
