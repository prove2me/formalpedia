-- Prove2me | Theorems.hex_98.hex_f3.Thm_LateralTheory_CohomologicalPurity_offContBasic_of
-- name    : LateralTheory.CohomologicalPurity.offContBasic_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:45:49.896497+00:00
-- url     : https://prove2.me/theorems/98f3b90d-a77a-4700-a448-ea01b1d0f10f
-- title:
--   Cohomological Purity: off Cont Basic of
-- statement:
--   The Cohomological Purity construction uses the off Cont Basic of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L190-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L190-L236

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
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
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.offContBasic_of : OffContBasic := by sorry
