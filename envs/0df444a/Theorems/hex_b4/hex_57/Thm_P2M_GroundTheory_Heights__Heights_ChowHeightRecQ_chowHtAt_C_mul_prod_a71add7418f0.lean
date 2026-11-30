-- Prove2me | Theorems.hex_b4.hex_57.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_C_mul_prod_a71add7418f0
-- name    : P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_C_mul_prod_a71add7418f0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:27:27.553659+00:00
-- url     : https://prove2.me/theorems/b457d59d-f792-55a3-a26d-804c146cd709
-- title:
--   P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At C mul prod a71add7418f0: P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At C mul prod a71add7418f0
-- statement:
--   The P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At C mul prod a71add7418f0 construction uses the P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At C mul prod a71add7418f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L61-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L61-L85

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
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
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_C_mul_prod_a71add7418f0 (h : HermNorm n) {k : ℕ} {ι : Type*} (s : Finset ι) (m d : ι → ℕ)
    (g : ι → MvPolynomial (Fin k × Fin n) ℚ) (hg : ∀ i ∈ s, g i ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    chowHtAt h k (∑ i ∈ s, m i * d i) (C c * ∏ i ∈ s, g i ^ m i) =
      ∑ i ∈ s, (m i : ℝ) * chowHtAt h k (d i) (g i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowHeightRecQ».«chowHtAt_C_mul_prod» := P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_C_mul_prod_a71add7418f0
