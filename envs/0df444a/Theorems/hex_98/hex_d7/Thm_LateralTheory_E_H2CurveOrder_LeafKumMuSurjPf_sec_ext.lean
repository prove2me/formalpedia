-- Prove2me | Theorems.hex_98.hex_d7.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_sec_ext
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.sec_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:16.603629+00:00
-- url     : https://prove2.me/theorems/98d7e978-25df-5bc2-90c7-9c8c6a419e1d
-- title:
--   Leaf Kum Mu Surj Pf: sec ext
-- statement:
--   The Leaf Kum Mu Surj Pf construction uses the sec ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPf.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPf.lean#L31-L33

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

theorem LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.sec_ext {R : Type} [CommRing R] (F : Shv R) {U : Scheme.{0}} (S : Sieve U) (hS : S ∈ Scheme.etaleTopology U)
    (a b : Sec F U) (h : ∀ ⦃V : Scheme.{0}⦄ (f : V ⟶ U), S f → Sec.res f a = Sec.res f b) : a = b := by sorry
