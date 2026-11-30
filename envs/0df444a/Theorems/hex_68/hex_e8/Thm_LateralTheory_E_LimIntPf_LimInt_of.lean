-- Prove2me | Theorems.hex_68.hex_e8.Thm_LateralTheory_E_LimIntPf_LimInt_of
-- name    : LateralTheory.E.LimIntPf.LimInt_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:58:26.565044+00:00
-- url     : https://prove2.me/theorems/68e88b59-159e-5940-a164-54468dfee76c
-- title:
--   Lim Int Pf: Lim Int of
-- statement:
--   The Lim Int Pf construction uses the Lim Int of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LimIntPf.lean#L48-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LimIntPf.lean#L48-L62

import Definitions.hex_58.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_BuildCut
import Definitions.hex_e7.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_LimIntPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.CoverCut
open LateralTheory LateralTheory.E LateralTheory.E.LimIntPf

theorem LateralTheory.E.LimIntPf.LimInt_of : LateralTheory.E.BuildCut.LimInt := by sorry
