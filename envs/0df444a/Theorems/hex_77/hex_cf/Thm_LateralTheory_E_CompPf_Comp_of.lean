-- Prove2me | Theorems.hex_77.hex_cf.Thm_LateralTheory_E_CompPf_Comp_of
-- name    : LateralTheory.E.CompPf.Comp_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:42:03.703533+00:00
-- url     : https://prove2.me/theorems/77cf4bf9-aa6d-517d-9ceb-0d37c03cd622
-- title:
--   Comp Pf: Comp of
-- statement:
--   The Comp Pf construction uses the Comp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CompPf.lean#L43-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CompPf.lean#L43-L74

import Definitions.hex_8c.hex_73.Def_Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
import Definitions.hex_98.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CompPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.CompPf
open LateralTheory.E.t_E3Cut

theorem LateralTheory.E.CompPf.Comp_of : LateralTheory.E.AlgResPropsPf.Comp := by sorry
