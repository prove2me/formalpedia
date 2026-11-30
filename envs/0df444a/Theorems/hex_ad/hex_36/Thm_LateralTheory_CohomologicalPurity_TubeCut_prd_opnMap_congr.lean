-- Prove2me | Theorems.hex_ad.hex_36.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_opnMap_congr
-- name    : LateralTheory.CohomologicalPurity.TubeCut.prd_opnMap_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:23.925718+00:00
-- url     : https://prove2.me/theorems/ad36b39b-e27c-5331-afd3-481710fb99d4
-- title:
--   Tube Cut: prd opn Map congr
-- statement:
--   The Tube Cut construction uses the prd opn Map congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L94-L96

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

theorem LateralTheory.CohomologicalPurity.TubeCut.prd_opnMap_congr {X' X : Scheme.{0}} {f f' : X' ⟶ X} (e : f = f') (U' : X'.Opens) (U : X.Opens)
    (h : U' ≤ f ⁻¹ᵁ U) (h' : U' ≤ f' ⁻¹ᵁ U) : opnMap f U' U h = opnMap f' U' U h' := by sorry
