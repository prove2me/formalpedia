-- Prove2me | Theorems.hex_82.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_conj_entry
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.conj_entry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:57:03.4131+00:00
-- url     : https://prove2.me/theorems/8256e3a6-0f34-4d07-a4ed-2447c90db50e
-- title:
--   MG: conj entry
-- statement:
--   The MG construction uses the conj entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean#L61-L68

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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.conj_entry (H : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) (hij : i ≠ j) (s : ℂ) :
    ((1 - Eij i j s) * H * (1 + Eij i j s)) i j = H i j + s * (H i i - H j j) - s ^ 2 * H j i := by sorry
