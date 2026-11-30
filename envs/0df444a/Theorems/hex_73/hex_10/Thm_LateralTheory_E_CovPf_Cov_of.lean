-- Prove2me | Theorems.hex_73.hex_10.Thm_LateralTheory_E_CovPf_Cov_of
-- name    : LateralTheory.E.CovPf.Cov_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:24.936255+00:00
-- url     : https://prove2.me/theorems/73104566-e78f-51c6-ae21-b6c87343fe03
-- title:
--   Cov Pf: Cov of
-- statement:
--   The Cov Pf construction uses the Cov of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AicschOfImm.lean#L142-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AicschOfImm.lean#L142-L147

import Definitions.hex_57.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_AICAcycPf
import Definitions.hex_89.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_AicschOfImm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.CovPf

theorem LateralTheory.E.CovPf.Cov_of : LateralTheory.E.AICAcycPf.Cov := by sorry
