-- Prove2me | Theorems.hex_7a.hex_55.Thm_LateralTheory_CohomologicalPurity_TubeCut_leafDiscSum_ryrx
-- name    : LateralTheory.CohomologicalPurity.TubeCut.leafDiscSum_ryrx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:38.977641+00:00
-- url     : https://prove2.me/theorems/7a555a3a-5b7c-5441-bb74-65a35f815318
-- title:
--   Tube Cut: leaf Disc Sum ryrx
-- statement:
--   The Tube Cut construction uses the leaf Disc Sum ryrx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFstHocPf.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFstHocPf.lean#L31-L32

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_d4.hex_84.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFstHocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.leafDiscSum_ryrx : DiscreteSimplicialPresheafPreservesCoproducts := by sorry
