-- Prove2me | Theorems.hex_6c.hex_18.Thm_GlobalTheory_PDiv_FrobKerOrder_le_sq
-- name    : GlobalTheory.PDiv.FrobKerOrder.le_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T22:53:44.73143+00:00
-- url     : https://prove2.me/theorems/6c18478b-25e8-54ab-becd-c8d63b025d3b
-- title:
--   Frob Ker Order: le sq
-- statement:
--   The Frob Ker Order construction uses the le sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowFinrankCotangentLeFinrankFrobeniusKernelQuoti.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowFinrankCotangentLeFinrankFrobeniusKernelQuoti.lean#L78-L81

import Mathlib
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_59.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AevalSurjectiveOfSpanCotangent
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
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
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra TensorProduct
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDiv.FrobKerOrder
variable (p : ℕ) [hp : Fact p.Prime] (k H : Type) [Field k] [CharP k p] [CommRing H]
  [HopfAlgebra k H]
omit [CharP k p]

theorem GlobalTheory.PDiv.FrobKerOrder.le_sq : frobKerIdeal p k H ≤ augIdeal k H ^ 2 := by sorry
