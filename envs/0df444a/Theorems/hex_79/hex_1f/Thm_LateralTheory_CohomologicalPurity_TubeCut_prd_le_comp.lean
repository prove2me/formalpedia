-- Prove2me | Theorems.hex_79.hex_1f.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_le_comp
-- name    : LateralTheory.CohomologicalPurity.TubeCut.prd_le_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:23.869244+00:00
-- url     : https://prove2.me/theorems/791f1f70-71ab-5888-83bc-347bf208ec36
-- title:
--   Tube Cut: prd le comp
-- statement:
--   The Tube Cut construction uses the prd le comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L128-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L128-L132

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_1f.hex_00.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdRingPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.prd_le_comp {X'' X' X : Scheme.{0}} {f : X'' ⟶ X'} {g : X' ⟶ X} {U'' : X''.Opens} {U' : X'.Opens}
    {U : X.Opens} (h : U'' ≤ f ⁻¹ᵁ U') (h' : U' ≤ g ⁻¹ᵁ U) : U'' ≤ (f ≫ g) ⁻¹ᵁ U := by sorry
