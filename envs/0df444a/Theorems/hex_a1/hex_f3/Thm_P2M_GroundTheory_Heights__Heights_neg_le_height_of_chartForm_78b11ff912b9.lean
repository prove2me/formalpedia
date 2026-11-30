-- Prove2me | Theorems.hex_a1.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_neg_le_height_of_chartForm_78b11ff912b9
-- name    : P2M_GroundTheory_Heights__Heights_neg_le_height_of_chartForm_78b11ff912b9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:53:06.122819+00:00
-- url     : https://prove2.me/theorems/a1f38b4a-b078-4f84-b140-282d87c2c64c
-- title:
--   P2 M Ground Theory Heights  Heights neg le height of chart Form 78b11ff912b9: P2 M Ground Theory Heights  Heights neg le height of chart Form 78b11ff912b9
-- statement:
--   The P2 M Ground Theory Heights  Heights neg le height of chart Form 78b11ff912b9 construction uses the P2 M Ground Theory Heights  Heights neg le height of chart Form 78b11ff912b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L135-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L135-L255

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_3a.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LowerBound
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
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

theorem P2M_GroundTheory_Heights__Heights_neg_le_height_of_chartForm_78b11ff912b9 {P : ArithVariety n} {A : HermLine n}
    (s : IntegralSection P A.deg) {C : ℝ} (hs : s.SupNormLE A C) {x : Cone n (AlgebraicClosure ℚ)}
    (hx : x ∈ P.points (AlgebraicClosure ℚ)) {c : (k : ι) → Fin (n k + 1)} {d : ι → ℕ}
    {e : MvPolynomial (Coord n) ℤ} (he : IsChartForm P A.deg s.num s.den c d e)
    (hc : ∀ k, x k (c k) ≠ 0) (hex : evalCone x e ≠ 0) : -C ≤ height A x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«neg_le_height_of_chartForm» := P2M_GroundTheory_Heights__Heights_neg_le_height_of_chartForm_78b11ff912b9
