-- Prove2me | Theorems.hex_57.hex_8d.Thm_LateralTheory_E_LeafTensUPPf_tensorPresheafLift_comm
-- name    : LateralTheory.E.LeafTensUPPf.tensorPresheafLift_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:56:14.065117+00:00
-- url     : https://prove2.me/theorems/578dbf57-dcf2-5e18-a806-c736b1c87d9b
-- title:
--   Leaf Tens UPPf: tensor Presheaf Lift comm
-- statement:
--   The Leaf Tens UPPf construction uses the tensor Presheaf Lift comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensUPPf.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensUPPf.lean#L41-L44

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

theorem LateralTheory.E.LeafTensUPPf.tensorPresheafLift_comm (μ : Pair I J K) (w : ℤ) :
    liftP μ w ≫ (K.d w (w + 1)).hom = dTP I J w ≫ liftP μ (w + 1) := by sorry
