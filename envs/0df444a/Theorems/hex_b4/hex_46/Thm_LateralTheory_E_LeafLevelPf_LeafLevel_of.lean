-- Prove2me | Theorems.hex_b4.hex_46.Thm_LateralTheory_E_LeafLevelPf_LeafLevel_of
-- name    : LateralTheory.E.LeafLevelPf.LeafLevel_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:59.768181+00:00
-- url     : https://prove2.me/theorems/b446913d-8b77-501c-b73d-3a68c49ff952
-- title:
--   Leaf Level Pf: Leaf Level of
-- statement:
--   The Leaf Level Pf construction uses the Leaf Level of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLevelPf.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLevelPf.lean#L18-L29

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafLevelPf

theorem LateralTheory.E.LeafLevelPf.LeafLevel_of (hRel : LateralTheory.E.t_E6Cut.LeafRel) (hD : LeafDisc) (hF : LeafFilt) :
    LateralTheory.E.t_E6Cut.LeafLevel := by sorry
