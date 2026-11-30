-- Prove2me | Theorems.hex_8d.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_Eij_mul
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.Eij_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:33:40.315243+00:00
-- url     : https://prove2.me/theorems/8d501a54-ba8a-4b43-8815-7d070e61ffda
-- title:
--   MG: Eij mul
-- statement:
--   The MG construction uses the Eij mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean#L23-L29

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.Eij_mul (H : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) (s : ℂ) (a b : Fin r) :
    (Eij i j s * H) a b = if a = i then s * H j b else 0 := by sorry
