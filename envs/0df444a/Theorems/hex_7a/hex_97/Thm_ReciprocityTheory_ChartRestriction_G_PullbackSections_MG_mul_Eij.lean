-- Prove2me | Theorems.hex_7a.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_mul_Eij
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.mul_Eij
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:57:09.898712+00:00
-- url     : https://prove2.me/theorems/7a974f9e-530c-4f3f-a130-ccd4898001c8
-- title:
--   MG: mul Eij
-- statement:
--   The MG construction uses the mul Eij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean#L15-L21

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.mul_Eij (H : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) (s : ℂ) (a b : Fin r) :
    (H * Eij i j s) a b = if b = j then H a i * s else 0 := by sorry
