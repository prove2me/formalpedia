-- Prove2me | Theorems.hex_75.hex_20.Thm_LateralTheory_EtaleFoundations_PrimLocKumPf_etale_kum
-- name    : LateralTheory.EtaleFoundations.PrimLocKumPf.etale_kum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:32:14.381009+00:00
-- url     : https://prove2.me/theorems/7520d25b-502d-4fea-932f-f301b70c8978
-- title:
--   Prim Loc Kum Pf: etale kum
-- statement:
--   The Prim Loc Kum Pf construction uses the etale kum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder.lean#L37-L42

import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
import Definitions.hex_9b.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.PrimLocKumPf

theorem LateralTheory.EtaleFoundations.PrimLocKumPf.etale_kum {A : Type} [CommRing A] (q : ℕ) [NeZero q] (hq : IsUnit (q : A)) (u : Aˣ) :
    Algebra.Etale A (AdjoinRoot (kpol q (u : A))) := by sorry
