-- Prove2me | Theorems.hex_6b.hex_a0.Thm_LateralTheory_E_H2CurveOrder_LeafUnitRootPf_kf_comap_surj
-- name    : LateralTheory.E.H2CurveOrder.LeafUnitRootPf.kf_comap_surj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:47:11.913636+00:00
-- url     : https://prove2.me/theorems/6ba06a85-ded6-494b-825e-8ef431ba8b4f
-- title:
--   Leaf Unit Root Pf: kf comap surj
-- statement:
--   The Leaf Unit Root Pf construction uses the kf comap surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafUnitRootPf.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafUnitRootPf.lean#L54-L65

import Definitions.hex_97.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSecSurjPf
import Definitions.hex_32.hex_8b.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafUnitRootPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafUnitRootPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.H2CurveOrder.LeafUnitRootPf.kf_comap_surj (q : ℕ) [NeZero q] (b : Rˣ) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap R (AdjoinRoot (kf q b)))) := by sorry
