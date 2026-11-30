-- Prove2me | Theorems.hex_a3.hex_9c.Thm_LateralTheory_KummerTheory_InsepPf_eqv_of
-- name    : LateralTheory.KummerTheory.InsepPf.eqv_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:21:08.952298+00:00
-- url     : https://prove2.me/theorems/a39c131e-0124-5b6f-9c90-b2c450f60d44
-- title:
--   Insep Pf: eqv of
-- statement:
--   The Insep Pf construction uses the eqv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/InsepPf.lean#L81-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/InsepPf.lean#L81-L95

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_51.hex_d5.Def_Development_EtaleCohomology_KummerTheory_InsepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.InsepPf

theorem LateralTheory.KummerTheory.InsepPf.eqv_of (hA9 : A9) (hB2 : B2) (hTw : TwSec) (q : ℕ) [NeZero q] (i : ℤ) {P Q : Scheme.{0}} (m : P ⟶ Q)
    {A B : Type} [CommRing A] [CommRing B] (hA : SH A) (hB : SH B) (hq : IsUnit (q : A))
    (iP : P ≅ Spec (CommRingCat.of B)) (iQ : Q ≅ Spec (CommRingCat.of A)) : Eqv _ (sch.map m) (tw q i) := by sorry
