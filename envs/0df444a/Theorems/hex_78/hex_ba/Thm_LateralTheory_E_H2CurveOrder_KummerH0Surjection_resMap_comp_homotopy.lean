-- Prove2me | Theorems.hex_78.hex_ba.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_resMap_comp_homotopy
-- name    : LateralTheory.E.H2CurveOrder.KummerH0Surjection.resMap_comp_homotopy
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:45.762371+00:00
-- url     : https://prove2.me/theorems/78ba1a6c-e83e-5bbd-a3fe-36fa55d40497
-- title:
--   Kummer H0 Surjection: res Map comp homotopy
-- statement:
--   The Kummer H0 Surjection construction uses the res Map comp homotopy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/KummerH0Surjection.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/KummerH0Surjection.lean#L9-L17

import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf
open CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.KummerH0Surjection

theorem LateralTheory.E.H2CurveOrder.KummerH0Surjection.resMap_comp_homotopy (R : Type) [CommRing R] {F G L : Shv R} (f : F ⟶ G) (g : G ⟶ L) :
    Nonempty (Homotopy (resMap R (f ≫ g)) (resMap R f ≫ resMap R g)) := by sorry
