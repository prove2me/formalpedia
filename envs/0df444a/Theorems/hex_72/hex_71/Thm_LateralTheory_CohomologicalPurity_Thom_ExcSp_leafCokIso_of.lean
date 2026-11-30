-- Prove2me | Theorems.hex_72.hex_71.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafCokIso_of
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.leafCokIso_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:04:39.360132+00:00
-- url     : https://prove2.me/theorems/72717533-54ae-5cde-8253-2fa41063cc88
-- title:
--   Exc Sp: leaf Cok Iso of
-- statement:
--   The Exc Sp construction uses the leaf Cok Iso of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCokIsoPf.lean#L43-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCokIsoPf.lean#L43-L72

import Definitions.hex_67.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPfMono
import Definitions.hex_55.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCokIsoPf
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

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.leafCokIso_of (hF : LeafFreePb) : LeafCokIso := by sorry
