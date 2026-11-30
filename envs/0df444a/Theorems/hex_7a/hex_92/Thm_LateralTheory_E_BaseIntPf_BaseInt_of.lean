-- Prove2me | Theorems.hex_7a.hex_92.Thm_LateralTheory_E_BaseIntPf_BaseInt_of
-- name    : LateralTheory.E.BaseIntPf.BaseInt_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:42.411493+00:00
-- url     : https://prove2.me/theorems/7a924a14-b3f6-5451-894d-ff02d05760a8
-- title:
--   Base Int Pf: Base Int of
-- statement:
--   The Base Int Pf construction uses the Base Int of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BaseIntPf.lean#L35-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BaseIntPf.lean#L35-L53

import Definitions.hex_ed.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_77.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_BaseIntPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Topology
open LateralTheory LateralTheory.E LateralTheory.E.BaseIntPf

theorem LateralTheory.E.BaseIntPf.BaseInt_of : LateralTheory.E.BaseAICPf.BaseInt := by sorry
