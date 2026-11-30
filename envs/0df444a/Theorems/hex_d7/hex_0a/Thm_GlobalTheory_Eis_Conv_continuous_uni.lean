-- Prove2me | Theorems.hex_d7.hex_0a.Thm_GlobalTheory_Eis_Conv_continuous_uni
-- name    : GlobalTheory.Eis.Conv.continuous_uni
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:14:07.829762+00:00
-- url     : https://prove2.me/theorems/d70a1efb-ad32-5643-b7be-145d09cb9ae1
-- title:
--   Conv: continuous uni
-- statement:
--   The Conv construction uses the continuous uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L212-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L212-L215

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {E A : Type} [Field E] [CommRing A] [Nontrivial A] (j : E →+* A) {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] [DecidableEq ι] (e : n ⊕ n ≃ ι)
variable [TopologicalSpace A] [IsTopologicalRing A]
omit [Nontrivial A]

theorem GlobalTheory.Eis.Conv.continuous_uni : Continuous (uni (A := A) e) := by sorry
