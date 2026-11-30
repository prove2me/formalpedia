-- Prove2me | Theorems.hex_7c.hex_87.Thm_LateralTheory_E_LeafDescCut_p13_tensorProduct_map_eq_g3_p13
-- name    : LateralTheory.E.LeafDescCut.p13_tensorProduct_map_eq_g3_p13
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:57.807199+00:00
-- url     : https://prove2.me/theorems/7c87877e-64cc-5d4a-b530-42efb5526e83
-- title:
--   Leaf Desc Cut: p13 tensor Product map eq g3 p13
-- statement:
--   The Leaf Desc Cut construction uses the p13 tensor Product map eq g3 p13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescCut.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescCut.lean#L61-L67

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

theorem LateralTheory.E.LeafDescCut.p13_tensorProduct_map_eq_g3_p13 (A : Type) [CommRing A] (U V : Cov A) (g : U.B →ₐ[A] V.B) (x : U.B ⊗[A] U.B) :
    p13 A V (Algebra.TensorProduct.map g g x) = g3 A U V g (p13 A U x) := by sorry
