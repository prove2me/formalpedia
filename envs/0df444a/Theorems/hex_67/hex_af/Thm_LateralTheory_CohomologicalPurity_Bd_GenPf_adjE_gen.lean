-- Prove2me | Theorems.hex_67.hex_af.Thm_LateralTheory_CohomologicalPurity_Bd_GenPf_adjE_gen
-- name    : LateralTheory.CohomologicalPurity.Bd.GenPf.adjE_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:48:14.099142+00:00
-- url     : https://prove2.me/theorems/67afaea5-c26b-5e9e-8ff1-f181a691c6d9
-- title:
--   Gen Pf: adj E gen
-- statement:
--   The Gen Pf construction uses the adj E gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FreePMapMk.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FreePMapMk.lean#L48-L50

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_74.hex_2b.Def_Development_EtaleCohomology_CohomologicalPurity_FreePMapMk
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
open LateralTheory.CohomologicalPurity.Bd.GenPf
variable (R : Type) [CommRing R]

theorem LateralTheory.CohomologicalPurity.Bd.GenPf.adjE_gen (P : PSh) (G : Shv R) (φ : (free R).obj P ⟶ G) (U : Scheme.{0}) (x : P.obj (op U)) :
    ((adjE R P G φ).app (op U)).hom (mk R x) = Sec.map φ (freeGen R P U x) := by sorry
