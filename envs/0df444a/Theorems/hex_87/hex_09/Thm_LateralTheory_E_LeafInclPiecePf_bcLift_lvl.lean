-- Prove2me | Theorems.hex_87.hex_09.Thm_LateralTheory_E_LeafInclPiecePf_bcLift_lvl
-- name    : LateralTheory.E.LeafInclPiecePf.bcLift_lvl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:12:33.723124+00:00
-- url     : https://prove2.me/theorems/8709e76f-2f70-514a-9c2b-3a8c34b424dd
-- title:
--   Leaf Incl Piece Pf: bc Lift lvl
-- statement:
--   The Leaf Incl Piece Pf construction uses the bc Lift lvl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafInclPiecePf.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafInclPiecePf.lean#L27-L36

import Definitions.hex_1a.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclDescendPf
import Definitions.hex_5d.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf LateralTheory.E.LeafInclDescendPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafInclPiecePf

theorem LateralTheory.E.LeafInclPiecePf.bcLift_lvl {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R R1 R'' : Subalgebra k Ω} (h1 : R ≤ R1)
    (h : R ≤ R'') (h1' : R1 ≤ R'') {Y D : Scheme.{0}} {g : Y ⟶ Sp Ω} {q : D ⟶ Sp R} {v : Y ⟶ D}
    (w : v ≫ q = g ≫ toR R) : bcLift h w ≫ lvl h1 h h1' q = bcLift h1 w := by sorry
