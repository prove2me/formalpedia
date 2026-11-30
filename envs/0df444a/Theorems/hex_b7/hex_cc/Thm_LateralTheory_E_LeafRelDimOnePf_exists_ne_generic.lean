-- Prove2me | Theorems.hex_b7.hex_cc.Thm_LateralTheory_E_LeafRelDimOnePf_exists_ne_generic
-- name    : LateralTheory.E.LeafRelDimOnePf.exists_ne_generic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:57:34.607844+00:00
-- url     : https://prove2.me/theorems/b7ccb748-f4c1-52e5-9114-9dd8c159a4e7
-- title:
--   Leaf Rel Dim One Pf: exists ne generic
-- statement:
--   The Leaf Rel Dim One Pf construction uses the exists ne generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelDimOnePf.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRelDimOnePf.lean#L9-L17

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

theorem LateralTheory.E.LeafRelDimOnePf.exists_ne_generic {C : Scheme.{0}} [IsIntegral C] (hd : topologicalKrullDim C = 1) :
    ∃ x : C, x ≠ genericPoint C := by sorry
