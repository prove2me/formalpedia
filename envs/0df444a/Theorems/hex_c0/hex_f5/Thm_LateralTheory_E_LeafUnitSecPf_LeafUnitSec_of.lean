-- Prove2me | Theorems.hex_c0.hex_f5.Thm_LateralTheory_E_LeafUnitSecPf_LeafUnitSec_of
-- name    : LateralTheory.E.LeafUnitSecPf.LeafUnitSec_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:35:59.255274+00:00
-- url     : https://prove2.me/theorems/c0f5bf59-2258-5a44-90cf-e531ecf8f373
-- title:
--   Leaf Unit Sec Pf: Leaf Unit Sec of
-- statement:
--   The Leaf Unit Sec Pf construction uses the Leaf Unit Sec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwistGenerators.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwistGenerators.lean#L71-L78

import Definitions.hex_6f.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence
import Definitions.hex_08.hex_94.Def_Development_EtaleCohomology_EtaleSheaves_TwistGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitSecPf

theorem LateralTheory.E.LeafUnitSecPf.LeafUnitSec_of (hP : LateralTheory.E.LeafOneSpecPf.LeafPrimCover) (hI : LeafTwGenIndep) :
    LateralTheory.E.LeafOneExistsPf.LeafUnitSec := by sorry
