-- Prove2me | Theorems.hex_51.hex_0e.Thm_LateralTheory_CohomologicalPurity_ZornPf_LeafZorn_of
-- name    : LateralTheory.CohomologicalPurity.ZornPf.LeafZorn_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:34:51.980424+00:00
-- url     : https://prove2.me/theorems/510e1360-79e4-582e-a1c8-f42e0dfb7545
-- title:
--   Zorn Pf: Leaf Zorn of
-- statement:
--   The Zorn Pf construction uses the Leaf Zorn of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZornPf.lean#L70-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZornPf.lean#L70-L156

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_e3.hex_b9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafZornPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ZornPf
open LateralTheory.CohomologicalPurity.Cl

theorem LateralTheory.CohomologicalPurity.ZornPf.LeafZorn_of : LeafZorn := by sorry
