-- Prove2me | Theorems.hex_b0.hex_7c.Thm_LateralTheory_EtaleFoundations_PrimLocKumPf_root_isUnit
-- name    : LateralTheory.EtaleFoundations.PrimLocKumPf.root_isUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:31:34.274132+00:00
-- url     : https://prove2.me/theorems/b07cd0d7-86f1-5313-94d2-6dfb0d9e2974
-- title:
--   Prim Loc Kum Pf: root is Unit
-- statement:
--   The Prim Loc Kum Pf construction uses the root is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder.lean#L23-L27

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

theorem LateralTheory.EtaleFoundations.PrimLocKumPf.root_isUnit {A : Type} [CommRing A] (q : ℕ) [NeZero q] (u : Aˣ) :
    IsUnit (AdjoinRoot.root (kpol q (u : A))) := by sorry
