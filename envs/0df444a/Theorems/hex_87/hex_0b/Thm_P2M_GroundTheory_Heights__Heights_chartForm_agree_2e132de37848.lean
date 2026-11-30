-- Prove2me | Theorems.hex_87.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_chartForm_agree_2e132de37848
-- name    : P2M_GroundTheory_Heights__Heights_chartForm_agree_2e132de37848
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:56:05.954081+00:00
-- url     : https://prove2.me/theorems/870b20dc-4f5e-440b-8e8f-70e987d07f35
-- title:
--   P2 M Ground Theory Heights  Heights chart Form agree 2e132de37848: P2 M Ground Theory Heights  Heights chart Form agree 2e132de37848
-- statement:
--   The P2 M Ground Theory Heights  Heights chart Form agree 2e132de37848 construction uses the P2 M Ground Theory Heights  Heights chart Form agree 2e132de37848 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L104-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/LowerBound.lean#L104-L119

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

theorem P2M_GroundTheory_Heights__Heights_chartForm_agree_2e132de37848 {P : ArithVariety n} {a : ι → ℤ} {num den : MvPolynomial (Coord n) ℤ}
    (hden : den ∉ P.ideal) {c c' : (k : ι) → Fin (n k + 1)} {d d' : ι → ℕ}
    {e e' : MvPolynomial (Coord n) ℤ} (he : IsChartForm P a num den c d e)
    (he' : IsChartForm P a num den c' d' e') {F : Type*} [CommRing F] {z : Cone n F}
    (hz : z ∈ P.points F) :
    evalCone z e * evalCone z (chartMonomial c' d') = evalCone z e' * evalCone z (chartMonomial c d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«chartForm_agree» := P2M_GroundTheory_Heights__Heights_chartForm_agree_2e132de37848
