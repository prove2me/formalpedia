-- Prove2me | Theorems.hex_50.hex_fa.Thm_LateralTheory_E_LeafUnitSecPf_Indep_LeafUnitSec_of
-- name    : LateralTheory.E.LeafUnitSecPf.Indep.LeafUnitSec_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:57:22.478686+00:00
-- url     : https://prove2.me/theorems/50fa417d-0e41-58fe-bd41-834c8a67833e
-- title:
--   Indep: Leaf Unit Sec of
-- statement:
--   The Indep construction uses the Leaf Unit Sec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwistGenerators/LeafTwGenIndepOf.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwistGenerators/LeafTwGenIndepOf.lean#L28-L30

import Definitions.hex_08.hex_94.Def_Development_EtaleCohomology_EtaleSheaves_TwistGenerators
import Definitions.hex_4e.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_TwistGenerators_LeafTwGenIndepOf
import Theorems.hex_c0.hex_f5.Thm_LateralTheory_E_LeafUnitSecPf_LeafUnitSec_of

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitSecPf LateralTheory.E.LeafUnitSecPf.Indep

theorem LateralTheory.E.LeafUnitSecPf.Indep.LeafUnitSec_of (hP : LateralTheory.E.LeafOneSpecPf.LeafPrimCover) (hL : LeafPowLocal) :
    LateralTheory.E.LeafOneExistsPf.LeafUnitSec := by sorry
