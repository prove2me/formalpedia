-- Prove2me | Theorems.hex_52.hex_d2.Thm_LateralTheory_E_ProdPf_Prod_of
-- name    : LateralTheory.E.ProdPf.Prod_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:02:57.685896+00:00
-- url     : https://prove2.me/theorems/52d2cb55-189e-544f-b1b8-2e0a4bbc7566
-- title:
--   Prod Pf: Prod of
-- statement:
--   The Prod Pf construction uses the Prod of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdPf.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdPf.lean#L79-L81

import Definitions.hex_a6.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_ChowGraphCut
import Definitions.hex_01.hex_7a.Def_Development_EtaleCohomology_EtaleSheaves_ProdPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut LateralTheory.E.ChowGraphCut
open LateralTheory LateralTheory.E LateralTheory.E.ProdPf

theorem LateralTheory.E.ProdPf.Prod_of (hI : IterComp) : LateralTheory.E.ChowGraphCut.Prod := by sorry
