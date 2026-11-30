-- Prove2me | Theorems.hex_c7.hex_c4.Thm_GlobalTheory_Eis_Conv_blk_mul_uni
-- name    : GlobalTheory.Eis.Conv.blk_mul_uni
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:14:04.33012+00:00
-- url     : https://prove2.me/theorems/c7c40a48-779a-56ec-a967-cf23fefa5d0a
-- title:
--   Conv: blk mul uni
-- statement:
--   The Conv construction uses the blk mul uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L25-L27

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

theorem GlobalTheory.Eis.Conv.blk_mul_uni (a d : GL n A) (S : Matrix n n A) :
    blkGL e (a, d) * uni e S = uni e (a.1 * S * d⁻¹.1) * blkGL e (a, d) := by sorry
