-- Prove2me | Theorems.hex_ae.hex_1c.Thm_GlobalTheory_Eis_Conv_blk_mem
-- name    : GlobalTheory.Eis.Conv.blk_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:14:20.958748+00:00
-- url     : https://prove2.me/theorems/ae1c8bfc-80f1-5036-aea9-32cc0a365111
-- title:
--   Conv: blk mem
-- statement:
--   The Conv construction uses the blk mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L56-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L56-L56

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
variable {A : Type} [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  (e : n ⊕ n ≃ ι)
variable [Invertible (2 : A)]

theorem GlobalTheory.Eis.Conv.blk_mem (a d : GL n A) : blkGL e (a, d) ∈ upper e := by sorry
