-- Prove2me | Theorems.hex_75.hex_7b.Thm_LateralTheory_CohomologicalPurity_Bd_GenPf_freePresheafDesc_app_mk
-- name    : LateralTheory.CohomologicalPurity.Bd.GenPf.freePresheafDesc_app_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:48:51.623677+00:00
-- url     : https://prove2.me/theorems/757b9257-99d7-5777-8f6f-a5c4034d9f84
-- title:
--   Gen Pf: free Presheaf Desc app mk
-- statement:
--   The Gen Pf construction uses the free Presheaf Desc app mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FreePMapMk.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FreePMapMk.lean#L75-L79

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

theorem LateralTheory.CohomologicalPurity.Bd.GenPf.freePresheafDesc_app_mk (P : PSh) (G : Shv R) (t : ∀ U : Scheme.{0}, P.obj (op U) → Sec G U)
    (ht : ∀ {V U : Scheme.{0}} (g : V ⟶ U) (x : P.obj (op U)), Sec.res g (t U x) = t V (P.map g.op x))
    (U : Scheme.{0}) (x : P.obj (op U)) : ((descP R P G t ht).app (op U)).hom (mk R x) = t U x := by sorry
