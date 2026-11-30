-- Prove2me | Theorems.hex_c3.hex_da.Thm_LateralTheory_E_LeafRelDimOnePf_LeafRelDimOne_of
-- name    : LateralTheory.E.LeafRelDimOnePf.LeafRelDimOne_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:57:41.795713+00:00
-- url     : https://prove2.me/theorems/c3da5d40-e943-5f81-9595-5930cb5bfa96
-- title:
--   Leaf Rel Dim One Pf: Leaf Rel Dim One of
-- statement:
--   The Leaf Rel Dim One Pf construction uses the Leaf Rel Dim One of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelDimOnePf.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelDimOnePf.lean#L70-L80

import Definitions.hex_5e.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_LeafSmoothOfNormalPf
import Definitions.hex_a5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsNeZeroIsStandardSmoothOfRelativeDimension
import Definitions.hex_9f.hex_90.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelDimOnePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafRelDimOnePf

theorem LateralTheory.E.LeafRelDimOnePf.LeafRelDimOne_of : LateralTheory.E.LeafSmoothOfNormalPf.LeafRelDimOne := by sorry
