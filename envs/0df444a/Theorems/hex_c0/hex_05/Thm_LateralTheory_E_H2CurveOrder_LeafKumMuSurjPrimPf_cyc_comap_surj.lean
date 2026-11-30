-- Prove2me | Theorems.hex_c0.hex_05.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPrimPf_cyc_comap_surj
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuSurjPrimPf.cyc_comap_surj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:56:14.183309+00:00
-- url     : https://prove2.me/theorems/c00538e8-e458-5355-b217-463442878d44
-- title:
--   Leaf Kum Mu Surj Prim Pf: cyc comap surj
-- statement:
--   The Leaf Kum Mu Surj Prim Pf construction uses the cyc comap surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPrimPf.lean#L71-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPrimPf.lean#L71-L85

import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
import Definitions.hex_57.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPrimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPrimPf

theorem LateralTheory.E.H2CurveOrder.LeafKumMuSurjPrimPf.cyc_comap_surj (q : ℕ) (B : Type) [CommRing B] (hq : IsUnit (q : B)) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap B (cycPair q B hq).Ring)) := by sorry
