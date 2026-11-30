-- Prove2me | Theorems.hex_d0.hex_dc.Thm_LateralTheory_E_DiagramDescent_sq
-- name    : LateralTheory.E.DiagramDescent.sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:13:27.014196+00:00
-- url     : https://prove2.me/theorems/d0dcc876-4999-5f35-92bb-bd1f97f91f63
-- title:
--   Diagram Descent: sq
-- statement:
--   The Diagram Descent construction uses the sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagramDescent.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagramDescent.lean#L32-L36

import Definitions.hex_24.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LeafReducedSmooth
import Definitions.hex_45.hex_61.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendMapPf
import Definitions.hex_74.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjGluePf
import Definitions.hex_1a.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclDescendPf
import Definitions.hex_d8.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_DgMapIsPullback
import Definitions.hex_f2.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LeafPairRelPf
import Definitions.hex_6a.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafTripleFPPf
import Definitions.hex_94.hex_c0.Def_Development_EtaleCohomology_EtaleSheaves_DiagramDescent
import Theorems.hex_e3.hex_67.Thm_LateralTheory_E_LeafMapFPPf_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafDescendFPPf
open LateralTheory LateralTheory.E LateralTheory.E.DiagramDescent

theorem LateralTheory.E.DiagramDescent.sq {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R R' : Subalgebra k Ω} (hR : R ≤ R')
    {C D : Scheme.{0}} {g : D ⟶ Sp R} {v : C ⟶ D} {c : C ⟶ Sp Ω} (h : IsPullback v c g (toR R)) :
    IsPullback (pullback.lift v (c ≫ toR R') (cond hR h)) c (pullback.snd g (incl hR)) (toR R') := by sorry
