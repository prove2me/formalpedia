-- Prove2me | Theorems.hex_4e.hex_99.Thm_LateralTheory_E_LeafTwTensExPf_tau_isTensor
-- name    : LateralTheory.E.LeafTwTensExPf.tau_isTensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:06.010331+00:00
-- url     : https://prove2.me/theorems/4e99e693-4684-53f6-8da9-e40681c271e3
-- title:
--   Leaf Tw Tens Ex Pf: tau is Tensor
-- statement:
--   The Leaf Tw Tens Ex Pf construction uses the tau is Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensExPf.lean#L161-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensExPf.lean#L161-L171

import Definitions.hex_16.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPf
import Definitions.hex_9f.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwTensExPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwTensExPf
open Classical
variable {R : Type} [CommRing R] (I J : Cx R)

theorem LateralTheory.E.LeafTwTensExPf.tau_isTensor : (tau I J).IsTensor := by sorry
