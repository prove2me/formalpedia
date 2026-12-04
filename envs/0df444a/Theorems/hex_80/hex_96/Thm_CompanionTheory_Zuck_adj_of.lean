-- Prove2me | Theorems.hex_80.hex_96.Thm_CompanionTheory_Zuck_adj_of
-- name    : CompanionTheory.Zuck.adj_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:15:10.768596+00:00
-- url     : https://prove2.me/theorems/80967aff-081f-5de6-b0b2-5fefc13fa8d5
-- title:
--   Zuck: adj of
-- statement:
--   The Zuck construction uses the adj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/AdjFromApply.lean#L131-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/AdjFromApply.lean#L131-L145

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

theorem CompanionTheory.Zuck.adj_of (hC : HomCat) (hM : MatHom) (hT : TensHom) : Adj := by sorry
