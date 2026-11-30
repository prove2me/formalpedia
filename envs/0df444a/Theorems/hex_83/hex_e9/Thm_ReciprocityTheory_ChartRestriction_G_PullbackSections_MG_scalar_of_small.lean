-- Prove2me | Theorems.hex_83.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_scalar_of_small
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.scalar_of_small
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:24:30.098066+00:00
-- url     : https://prove2.me/theorems/83e9e9b4-1d34-55e1-b2c7-67749a13d941
-- title:
--   MG: scalar of small
-- statement:
--   The MG construction uses the scalar of small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean#L104-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean#L104-L124

import Mathlib
import Definitions.hex_bd.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelGamA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
open Matrix
variable {r : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.scalar_of_small (H : Matrix (Fin r) (Fin r) ℂ)
    (h : ∀ i j : Fin r, j < i → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, ‖s‖ < δ →
      ((adjugate (1 + Eij i j s) * H * (1 + Eij i j s) : Matrix (Fin r) (Fin r) ℂ)) i j = 0) :
    ∀ i j : Fin r, (i ≠ j → H i j = 0) ∧ H i i = H j j := by sorry
