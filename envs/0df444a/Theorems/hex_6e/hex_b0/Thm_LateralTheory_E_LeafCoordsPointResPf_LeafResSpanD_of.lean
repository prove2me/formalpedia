-- Prove2me | Theorems.hex_6e.hex_b0.Thm_LateralTheory_E_LeafCoordsPointResPf_LeafResSpanD_of
-- name    : LateralTheory.E.LeafCoordsPointResPf.LeafResSpanD_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:04:52.494486+00:00
-- url     : https://prove2.me/theorems/6eb09b76-f8ef-57ea-b882-bc33346c9d1c
-- title:
--   Leaf Coords Point Res Pf: Leaf Res Span D of
-- statement:
--   The Leaf Coords Point Res Pf construction uses the Leaf Res Span D of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfNu.lean#L26-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfNu.lean#L26-L45

import Definitions.hex_f6.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfDelta
import Definitions.hex_35.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfNu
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
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B) (P : Ideal B) [P.IsPrime]

theorem LateralTheory.E.LeafCoordsPointResPf.LeafResSpanD_of (hQ : LeafResDimQ) : LeafResSpanD := by sorry
