-- Prove2me | Theorems.hex_d3.hex_e9.Thm_LateralTheory_E_LeafSecRepPf_yE_sub
-- name    : LateralTheory.E.LeafSecRepPf.yE_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:04:23.04388+00:00
-- url     : https://prove2.me/theorems/d3e94e4c-041d-53f1-b850-671e8536bed0
-- title:
--   Leaf Sec Rep Pf: y E sub
-- statement:
--   The Leaf Sec Rep Pf construction uses the y E sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSecRepPf.lean#L76-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSecRepPf.lean#L76-L77

import Definitions.hex_d1.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafShIsoOf
import Definitions.hex_c5.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_LeafSecRepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafSecRepPf
open LateralTheory.E.LeafDegCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafShIsoPf LateralTheory.E.LeafShIsoPf.Sh
universe u
variable {C : Type u} [Category.{0} C] (R : Type 1) [Ring R]

theorem LateralTheory.E.LeafSecRepPf.yE_sub {G : Cᵒᵖ ⥤ ModuleCat.{1} R} (U : C) (η η' : (FP R).obj U ⟶ G) :
    yE R G U (η - η') = yE R G U η - yE R G U η' := by sorry
