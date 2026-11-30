-- Prove2me | Theorems.hex_ba.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_slice_rescale_e79a02df1e0e
-- name    : P2M_GroundTheory_Heights__Heights_slice_rescale_e79a02df1e0e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:10.682973+00:00
-- url     : https://prove2.me/theorems/baf21687-a613-5d21-b872-7348611a7606
-- title:
--   P2 M Ground Theory Heights  Heights slice rescale e79a02df1e0e: P2 M Ground Theory Heights  Heights slice rescale e79a02df1e0e
-- statement:
--   The P2 M Ground Theory Heights  Heights slice rescale e79a02df1e0e construction uses the P2 M Ground Theory Heights  Heights slice rescale e79a02df1e0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PFormIntSlice.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PFormIntSlice.lean#L47-L58

import Mathlib
import Definitions.hex_8d.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StFormIntSlice
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_4f.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StVarIntChartChange
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_75.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFsLogSmul
import Definitions.hex_b4.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PPointLine
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_b5.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntSlice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets
open scoped ContDiff
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_slice_rescale_e79a02df1e0e {W : Ideal (MvPolynomial (Fin n) ℂ)} (hW : IsHomogIdeal W) (ℓ ℓ' x : Fin n → ℂ)
    (hx : x ∈ zeroSet (W ⊔ Ideal.span {linForm ℓ' - 1}) \ {x | linEval ℓ x = 0}) :
    (linEval ℓ x)⁻¹ • x ∈ zeroSet (W ⊔ Ideal.span {linForm ℓ - 1}) \ {x | linEval ℓ' x = 0} ∧
      (linEval ℓ' ((linEval ℓ x)⁻¹ • x))⁻¹ • ((linEval ℓ x)⁻¹ • x) = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«slice_rescale» := P2M_GroundTheory_Heights__Heights_slice_rescale_e79a02df1e0e
