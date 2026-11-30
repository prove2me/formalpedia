-- Prove2me | Theorems.hex_d5.hex_67.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_sec_glue
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.sec_glue
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:23.593187+00:00
-- url     : https://prove2.me/theorems/d56778a6-63f6-5f59-bd68-03d871390a00
-- title:
--   Leaf Kum Mu Surj Pf: sec glue
-- statement:
--   The Leaf Kum Mu Surj Pf construction uses the sec glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPf.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPf.lean#L35-L44

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf

theorem LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.sec_glue {R : Type} [CommRing R] (F : Shv R) {U : Scheme.{0}} (S : Sieve U) (hS : S ∈ Scheme.etaleTopology U)
    (t : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ U), S f → Sec F V)
    (ht : ∀ ⦃W V : Scheme.{0}⦄ (g : W ⟶ V) (f : V ⟶ U) (hf : S f), t (g ≫ f) (S.downward_closed hf g) = Sec.res g (t f hf)) :
    ∃ a : Sec F U, ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ U) (hf : S f), Sec.res f a = t f hf := by sorry
