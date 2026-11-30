-- Prove2me | Theorems.hex_57.hex_00.Thm_LateralTheory_CohomologicalPurity_Cl_dbl_id
-- name    : LateralTheory.CohomologicalPurity.Cl.dbl_id
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:36:49.727264+00:00
-- url     : https://prove2.me/theorems/57002fbe-04cf-50d6-a450-39bdfcd4790c
-- title:
--   Cl: dbl id
-- statement:
--   The Cl construction uses the dbl id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescPf.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDescPf.lean#L44-L49

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl

theorem LateralTheory.CohomologicalPurity.Cl.dbl_id (P : Arrow Spc) : dbl.map (𝟙 P) = 𝟙 _ := by sorry
