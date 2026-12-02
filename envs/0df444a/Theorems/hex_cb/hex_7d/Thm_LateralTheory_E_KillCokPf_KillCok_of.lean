-- Prove2me | Theorems.hex_cb.hex_7d.Thm_LateralTheory_E_KillCokPf_KillCok_of
-- name    : LateralTheory.E.KillCokPf.KillCok_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T15:48:14.389657+00:00
-- url     : https://prove2.me/theorems/cb7d138c-a15d-5d23-9e23-eb008f93924c
-- title:
--   Kill Cok Pf: Kill Cok of
-- statement:
--   The Kill Cok Pf construction uses the Kill Cok of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CokernelKilling.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CokernelKilling.lean#L25-L36

import Definitions.hex_9b.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent_DescLocOf
import Definitions.hex_b0.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf
open LateralTheory LateralTheory.E LateralTheory.E.KillCokPf

theorem LateralTheory.E.KillCokPf.KillCok_of (hC : Coprod) (hP : Pointwise) (hA : Assemble) : LateralTheory.E.DescLocPf.Fine.KillCok := by sorry
