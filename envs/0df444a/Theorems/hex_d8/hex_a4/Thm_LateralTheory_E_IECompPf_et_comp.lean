-- Prove2me | Theorems.hex_d8.hex_a4.Thm_LateralTheory_E_IECompPf_et_comp
-- name    : LateralTheory.E.IECompPf.et_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:39:22.798157+00:00
-- url     : https://prove2.me/theorems/d8a44ad0-85d9-5cae-be5a-ae5f47c5c75b
-- title:
--   IEComp Pf: et comp
-- statement:
--   The IEComp Pf construction uses the et comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IECompPf.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IECompPf.lean#L13-L17

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_f0.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_IECompPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.IECompPf
open LateralTheory.E.t_E3Cut

theorem LateralTheory.E.IECompPf.et_comp : Et.IsStableUnderComposition := by sorry
