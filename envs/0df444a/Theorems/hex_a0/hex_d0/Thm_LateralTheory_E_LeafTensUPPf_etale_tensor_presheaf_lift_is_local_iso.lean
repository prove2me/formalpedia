-- Prove2me | Theorems.hex_a0.hex_d0.Thm_LateralTheory_E_LeafTensUPPf_etale_tensor_presheaf_lift_is_local_iso
-- name    : LateralTheory.E.LeafTensUPPf.etale_tensor_presheaf_lift_is_local_iso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:56:13.487806+00:00
-- url     : https://prove2.me/theorems/a0d07801-835a-596a-99d6-bb44e7bc828d
-- title:
--   Leaf Tens UPPf: etale tensor presheaf lift is local iso
-- statement:
--   The Leaf Tens UPPf construction uses the etale tensor presheaf lift is local iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensUPPf.lean#L46-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensUPPf.lean#L46-L66

import Definitions.hex_1d.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_PairExtensionOfTensorUniversal
import Definitions.hex_21.hex_27.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensUPPf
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
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafTensUPPf
open LateralTheory.E.LeafTwTensExPf
open Classical
variable {R : Type} [CommRing R] {I J K : Cx R}

theorem LateralTheory.E.LeafTensUPPf.etale_tensor_presheaf_lift_is_local_iso {T : Cx R} (τ : Pair I J T) (hτ : τ.IsTensor) (w : ℤ) :
    Scheme.etaleTopology.{0}.W (liftP τ w) := by sorry
