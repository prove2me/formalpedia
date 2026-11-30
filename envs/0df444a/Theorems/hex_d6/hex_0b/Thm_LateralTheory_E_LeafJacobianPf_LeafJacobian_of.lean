-- Prove2me | Theorems.hex_d6.hex_0b.Thm_LateralTheory_E_LeafJacobianPf_LeafJacobian_of
-- name    : LateralTheory.E.LeafJacobianPf.LeafJacobian_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:18.292464+00:00
-- url     : https://prove2.me/theorems/d60b03f5-97cd-5ebd-a8c1-6f6aedad0eef
-- title:
--   Leaf Jacobian Pf: Leaf Jacobian of
-- statement:
--   The Leaf Jacobian Pf construction uses the Leaf Jacobian of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafJacobianPf.lean#L55-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafJacobianPf.lean#L55-L96

import Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
import Definitions.hex_c9.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafJacobianPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafJacobianPf

theorem LateralTheory.E.LeafJacobianPf.LeafJacobian_of : LateralTheory.E.LeafChartRingPf.LeafJacobian := by sorry
