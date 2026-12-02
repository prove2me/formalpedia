-- Prove2me | Theorems.hex_66.hex_19.Thm_LateralTheory_E_DescLocPf_DescLoc_of
-- name    : LateralTheory.E.DescLocPf.DescLoc_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:28.497668+00:00
-- url     : https://prove2.me/theorems/66199c69-9921-5a62-b95c-ad6950a35123
-- title:
--   Desc Loc Pf: Desc Loc of
-- statement:
--   The Desc Loc Pf construction uses the Desc Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalDescent.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalDescent.lean#L29-L32

import Definitions.hex_b1.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_StalkCut
import Definitions.hex_03.hex_2e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut
open LateralTheory LateralTheory.E LateralTheory.E.DescLocPf

theorem LateralTheory.E.DescLocPf.DescLoc_of (hC : CokLoc) (hK : KerLoc) : LateralTheory.E.StalkCut.DescLoc := by sorry
