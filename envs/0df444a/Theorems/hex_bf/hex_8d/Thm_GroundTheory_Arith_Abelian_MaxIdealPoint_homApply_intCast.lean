-- Prove2me | Theorems.hex_bf.hex_8d.Thm_GroundTheory_Arith_Abelian_MaxIdealPoint_homApply_intCast
-- name    : GroundTheory.Arith.Abelian.MaxIdealPoint.homApply_intCast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:49:13.947016+00:00
-- url     : https://prove2.me/theorems/bf8decf4-23bc-4f52-9574-ebc5503b1c6b
-- title:
--   Max Ideal Point: hom Apply int Cast
-- statement:
--   The Max Ideal Point construction uses the hom Apply int Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupTorsion.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupTorsion.lean#L50-L56

import Mathlib
import Definitions.hex_88.hex_c9.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupFiltration
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_78.hex_b7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing GroundTheory.LocalField.FormalGroup
variable {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
open GroundTheory.Arith.Abelian.MaxIdealPoint
variable {F G H : FormalGroup 𝒪}

theorem GroundTheory.Arith.Abelian.MaxIdealPoint.homApply_intCast [F.IsComm] (n : ℤ) (x : MaxIdealPoint F) :
    homApply (n : Hom F F) x = n • x := by sorry
