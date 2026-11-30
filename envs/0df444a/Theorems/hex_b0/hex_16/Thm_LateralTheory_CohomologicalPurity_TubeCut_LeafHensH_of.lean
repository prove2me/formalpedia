-- Prove2me | Theorems.hex_b0.hex_16.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafHensH_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafHensH_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:59.645635+00:00
-- url     : https://prove2.me/theorems/b016cb17-eba9-54e9-8a00-69636c127347
-- title:
--   Tube Cut: Leaf Hens H of
-- statement:
--   The Tube Cut construction uses the Leaf Hens H of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHensHPf.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHensHPf.lean#L8-L10

import Definitions.hex_1d.hex_34.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdAffPf
import Definitions.hex_68.hex_0f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensHPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafHensH_of : LeafHensH := by sorry
