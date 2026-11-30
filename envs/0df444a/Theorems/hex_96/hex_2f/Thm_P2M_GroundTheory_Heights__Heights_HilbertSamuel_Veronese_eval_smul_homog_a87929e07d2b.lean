-- Prove2me | Theorems.hex_96.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_eval_smul_homog_a87929e07d2b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_eval_smul_homog_a87929e07d2b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:28:41.853002+00:00
-- url     : https://prove2.me/theorems/962f373c-2109-57ec-92a6-f3ebf29b2113
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese eval smul homog a87929e07d2b: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese eval smul homog a87929e07d2b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese eval smul homog a87929e07d2b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese eval smul homog a87929e07d2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecondVeronese.lean#L89-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecondVeronese.lean#L89-L100

import Mathlib
import Definitions.hex_66.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeronese
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory
open scoped ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.Veronese

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_eval_smul_homog_a87929e07d2b {ι : Type*} {φ : MvPolynomial ι ℂ} {n : ℕ} (hφ : φ.IsHomogeneous n) (c : ℂ)
    (z : ι → ℂ) : eval (c • z) φ = c ^ n * eval z φ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Veronese».«eval_smul_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_eval_smul_homog_a87929e07d2b
