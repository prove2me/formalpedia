-- Prove2me | Theorems.hex_a4.hex_f1.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_BB_iff
-- name    : Formalism.MainNotions.N.PlaceLabelTeichmuller.BB_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:32:13.121717+00:00
-- url     : https://prove2.me/theorems/a4f15dcf-4fa7-5be6-a0fc-b7073f552b0a
-- title:
--   Place Label Teichmuller: BB iff
-- statement:
--   The Place Label Teichmuller construction uses the BB iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L651-L658
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L651-L658

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
variable {g : ℕ} [Fact g.Prime]

theorem Formalism.MainNotions.N.PlaceLabelTeichmuller.BB_iff (N l : ℕ) : l ∈ Formalism.CyclotomicNorms.BB N g ↔ l ∈ Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.BB g N := by sorry
