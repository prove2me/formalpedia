-- Prove2me | Theorems.hex_56.hex_1f.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_opnMap_comp
-- name    : LateralTheory.CohomologicalPurity.TubeCut.prd_opnMap_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:35.790312+00:00
-- url     : https://prove2.me/theorems/561f7665-bd20-5b87-ace8-3f164ec359d9
-- title:
--   Tube Cut: prd opn Map comp
-- statement:
--   The Tube Cut construction uses the prd opn Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L85-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L85-L92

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

theorem LateralTheory.CohomologicalPurity.TubeCut.prd_opnMap_comp {X'' X' X : Scheme.{0}} (f : X'' ⟶ X') (g : X' ⟶ X) (U'' : X''.Opens) (U' : X'.Opens)
    (U : X.Opens) (h : U'' ≤ f ⁻¹ᵁ U') (h' : U' ≤ g ⁻¹ᵁ U) (h'' : U'' ≤ (f ≫ g) ⁻¹ᵁ U) :
    opnMap f U'' U' h ≫ opnMap g U' U h' = opnMap (f ≫ g) U'' U h'' := by sorry
