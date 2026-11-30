-- Prove2me | Theorems.hex_db.hex_0b.Thm_GroundTheory_Arith_Abelian_MaxIdealPoint_nsmul_bijective
-- name    : GroundTheory.Arith.Abelian.MaxIdealPoint.nsmul_bijective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:49:18.870903+00:00
-- url     : https://prove2.me/theorems/db0b4d3f-08a0-5bd0-bba0-e1462a8622b9
-- title:
--   Max Ideal Point: nsmul bijective
-- statement:
--   The Max Ideal Point construction uses the nsmul bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupTorsion.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupTorsion.lean#L71-L74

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

theorem GroundTheory.Arith.Abelian.MaxIdealPoint.nsmul_bijective [F.IsComm] {n : ℕ} (hn : IsUnit (n : 𝒪)) :
    Function.Bijective fun x : MaxIdealPoint F => n • x := by sorry
