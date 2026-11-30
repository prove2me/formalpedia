-- Prove2me | Theorems.hex_82.hex_af.Thm_LateralTheory_E_LeafDescCut_p12_tensorProduct_map_eq_g3_p12
-- name    : LateralTheory.E.LeafDescCut.p12_tensorProduct_map_eq_g3_p12
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:56.96013+00:00
-- url     : https://prove2.me/theorems/82af4056-8318-5ea6-a812-2747f424f642
-- title:
--   Leaf Desc Cut: p12 tensor Product map eq g3 p12
-- statement:
--   The Leaf Desc Cut construction uses the p12 tensor Product map eq g3 p12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescCut.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescCut.lean#L53-L59

import Definitions.hex_ca.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_H1MultiplicativeGroup
import Definitions.hex_33.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H1MultiplicativeGroup
open scoped TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafDescCut

theorem LateralTheory.E.LeafDescCut.p12_tensorProduct_map_eq_g3_p12 (A : Type) [CommRing A] (U V : Cov A) (g : U.B →ₐ[A] V.B) (x : U.B ⊗[A] U.B) :
    p12 A V (Algebra.TensorProduct.map g g x) = g3 A U V g (p12 A U x) := by sorry
