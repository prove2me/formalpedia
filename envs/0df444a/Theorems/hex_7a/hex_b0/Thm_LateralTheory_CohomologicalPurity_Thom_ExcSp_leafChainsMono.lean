-- Prove2me | Theorems.hex_7a.hex_b0.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafChainsMono
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.leafChainsMono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:01:08.076616+00:00
-- url     : https://prove2.me/theorems/7ab0bc41-a05b-534d-bf55-a55d49466f90
-- title:
--   Exc Sp: leaf Chains Mono
-- statement:
--   The Exc Sp construction uses the leaf Chains Mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcSpPfMono.lean#L22-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcSpPfMono.lean#L22-L39

import Definitions.hex_45.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPfCone
import Definitions.hex_67.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPfMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.leafChainsMono : LeafChainsMono := by sorry
