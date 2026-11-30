-- Prove2me | Theorems.hex_61.hex_c5.Thm_LateralTheory_E_LeafCoordsPointResPf_LeafResDimI_of
-- name    : LateralTheory.E.LeafCoordsPointResPf.LeafResDimI_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:02:41.246187+00:00
-- url     : https://prove2.me/theorems/61c5de8f-9334-5d59-ac0f-384a7b85a05d
-- title:
--   Leaf Coords Point Res Pf: Leaf Res Dim I of
-- statement:
--   The Leaf Coords Point Res Pf construction uses the Leaf Res Dim I of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfDelta.lean#L86-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfDelta.lean#L86-L93

import Definitions.hex_d0.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPf
import Definitions.hex_f6.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfDelta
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

theorem LateralTheory.E.LeafCoordsPointResPf.LeafResDimI_of (hS : LeafResSpanD) : LeafResDimI := by sorry
