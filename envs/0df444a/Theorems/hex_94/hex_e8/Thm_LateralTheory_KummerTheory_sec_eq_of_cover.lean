-- Prove2me | Theorems.hex_94.hex_e8.Thm_LateralTheory_KummerTheory_sec_eq_of_cover
-- name    : LateralTheory.KummerTheory.sec_eq_of_cover
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:28.00897+00:00
-- url     : https://prove2.me/theorems/94e87e9e-b01c-524e-b168-cfce4ec4ab28
-- title:
--   Kummer Theory: sec eq of cover
-- statement:
--   The Kummer Theory construction uses the sec eq of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PrimIsPrimitiveRoot.lean#L72-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PrimIsPrimitiveRoot.lean#L72-L90

import Definitions.hex_32.hex_f9.Def_Development_EtaleCohomology_KummerTheory_OneExPf
import Definitions.hex_b1.hex_45.Def_Development_EtaleCohomology_KummerTheory_PrimIsPrimitiveRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.sec_eq_of_cover {R : Type} [CommRing R] {F : Shv R} {U : Scheme.{0}} {ι : Type} (V : ι → U.Opens)
    (hV : TopologicalSpace.IsOpenCover V) (s t : Sec F U) (h : ∀ i, Sec.res (V i).ι s = Sec.res (V i).ι t) :
    s = t := by sorry
