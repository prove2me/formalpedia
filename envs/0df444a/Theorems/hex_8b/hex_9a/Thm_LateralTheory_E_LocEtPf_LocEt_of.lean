-- Prove2me | Theorems.hex_8b.hex_9a.Thm_LateralTheory_E_LocEtPf_LocEt_of
-- name    : LateralTheory.E.LocEtPf.LocEt_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:41:31.698842+00:00
-- url     : https://prove2.me/theorems/8b9ad155-d3f5-5dce-88cf-2b15fb1e5f79
-- title:
--   Loc Et Pf: Loc Et of
-- statement:
--   The Loc Et Pf construction uses the Loc Et of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocEtPf.lean#L15-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocEtPf.lean#L15-L53

import Definitions.hex_ec.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_GlobalPf
import Definitions.hex_ef.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_LocEtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.GlobalPf
open LateralTheory LateralTheory.E LateralTheory.E.LocEtPf

theorem LateralTheory.E.LocEtPf.LocEt_of : LocEt := by sorry
