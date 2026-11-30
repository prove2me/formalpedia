-- Prove2me | Theorems.hex_be.hex_08.Thm_LateralTheory_E_LeafTw0LocSplitPf_baerU
-- name    : LateralTheory.E.LeafTw0LocSplitPf.baerU
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:57:51.453601+00:00
-- url     : https://prove2.me/theorems/be086dd5-5764-5a1e-ba32-50f4c86c29f9
-- title:
--   Leaf Tw0 Loc Split Pf: baer U
-- statement:
--   The Leaf Tw0 Loc Split Pf construction uses the baer U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0LocSplitOf.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0LocSplitOf.lean#L13-L35

import Definitions.hex_20.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensMonoPf
import Definitions.hex_49.hex_2c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_ZModInj
import Definitions.hex_d8.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocSplitOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0LocSplitPf

theorem LateralTheory.E.LeafTw0LocSplitPf.baerU (q : ℕ) [NeZero q] : Module.Baer (ULift.{1} (ZMod q)) (ULift.{1} (ZMod q)) := by sorry
