-- Prove2me | Theorems.hex_57.hex_03.Thm_LateralTheory_E_PointwisePf_Pointwise_of
-- name    : LateralTheory.E.PointwisePf.Pointwise_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T16:15:26.249922+00:00
-- url     : https://prove2.me/theorems/5703e2e7-52b6-5a6c-b8ba-572320f3b124
-- title:
--   Pointwise Pf: Pointwise of
-- statement:
--   The Pointwise Pf construction uses the Pointwise of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PointwisePf.lean#L83-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PointwisePf.lean#L83-L83

import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
import Definitions.hex_3b.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_PointwisePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.PointwisePf

theorem LateralTheory.E.PointwisePf.Pointwise_of : LateralTheory.E.KillCokPf.Pointwise := by sorry
