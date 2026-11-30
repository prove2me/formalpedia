-- Prove2me | Theorems.hex_5f.hex_d0.Thm_LateralTheory_E_H2CurveOrder_LeafUnitRootPf_LeafUnitRoot_of
-- name    : LateralTheory.E.H2CurveOrder.LeafUnitRootPf.LeafUnitRoot_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:47:13.037129+00:00
-- url     : https://prove2.me/theorems/5fd095da-e3b1-4480-8e26-38f5bae875ff
-- title:
--   Leaf Unit Root Pf: Leaf Unit Root of
-- statement:
--   The Leaf Unit Root Pf construction uses the Leaf Unit Root of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafUnitRootPf.lean#L105-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafUnitRootPf.lean#L105-L128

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

theorem LateralTheory.E.H2CurveOrder.LeafUnitRootPf.LeafUnitRoot_of : LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf.LeafUnitRoot := by sorry
