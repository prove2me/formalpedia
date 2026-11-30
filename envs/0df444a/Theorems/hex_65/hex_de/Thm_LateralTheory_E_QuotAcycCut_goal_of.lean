-- Prove2me | Theorems.hex_65.hex_de.Thm_LateralTheory_E_QuotAcycCut_goal_of
-- name    : LateralTheory.E.QuotAcycCut.goal_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:11:53.596506+00:00
-- url     : https://prove2.me/theorems/65de3fa3-beac-5a46-b504-5cad5a51b5a2
-- title:
--   Quot Acyc Cut: goal of
-- statement:
--   The Quot Acyc Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/QuotAcycCut.lean#L17-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/QuotAcycCut.lean#L17-L43

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_e1.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_QuotAcycCut
import Theorems.hex_86.hex_ad.Thm_LateralTheory_E_t_E2Cut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.QuotAcycCut

theorem LateralTheory.E.QuotAcycCut.goal_of (hP : ProdAcyc) (hH : Hens) : LateralTheory.E.t_E2Cut.QuotAcyc := by sorry
