-- Prove2me | Theorems.hex_7b.hex_f2.Thm_CompanionTheory_Zuck_uR_int
-- name    : CompanionTheory.Zuck.uR_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:15:12.485348+00:00
-- url     : https://prove2.me/theorems/7bf27a64-4c6a-5b1a-99d3-a931b2061522
-- title:
--   Zuck: u R int
-- statement:
--   The Zuck construction uses the u R int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/AdjFromApply.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/AdjFromApply.lean#L74-L77

import Definitions.hex_6e.hex_9d.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_MultOne
import Definitions.hex_4e.hex_bc.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_AdjFromApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped Kronecker
noncomputable section
open CompanionTheory CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}

theorem CompanionTheory.Zuck.uR_int (F : FRep k r) (g : Mx k r) : uR F.ι * F.ρ g = (F.tens (triv k r)).ρ g * uR F.ι := by sorry
