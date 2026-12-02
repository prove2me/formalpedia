-- Prove2me | Theorems.hex_84.hex_10.Thm_LateralTheory_E_ColimPf_Colim_of
-- name    : LateralTheory.E.ColimPf.Colim_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T15:48:14.816759+00:00
-- url     : https://prove2.me/theorems/8410e496-e299-5f17-a868-5fcbe951114d
-- title:
--   Colim Pf: Colim of
-- statement:
--   The Colim Pf construction uses the Colim of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StrictHenselColimits.lean#L30-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StrictHenselColimits.lean#L30-L60

import Definitions.hex_24.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_SHLocPf
import Definitions.hex_7d.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_StrictHenselColimits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.SHLocPf
open LateralTheory LateralTheory.E LateralTheory.E.ColimPf

theorem LateralTheory.E.ColimPf.Colim_of (hA : Absorb) (hR : Rigid) (hD : Descend) : Colim := by sorry
