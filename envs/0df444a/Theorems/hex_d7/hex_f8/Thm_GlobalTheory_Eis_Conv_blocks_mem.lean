-- Prove2me | Theorems.hex_d7.hex_f8.Thm_GlobalTheory_Eis_Conv_blocks_mem
-- name    : GlobalTheory.Eis.Conv.blocks_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:14:10.65974+00:00
-- url     : https://prove2.me/theorems/d7f863db-fb8e-5509-97c8-b1cce7c45fc9
-- title:
--   Conv: blocks mem
-- statement:
--   The Conv construction uses the blocks mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L171-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L171-L173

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

theorem GlobalTheory.Eis.Conv.blocks_mem {R : Subring A} {a b c d : Matrix n n A} (ha : ∀ i k, a i k ∈ R) (hb : ∀ i k, b i k ∈ R)
    (hc : ∀ i k, c i k ∈ R) (hd : ∀ i k, d i k ∈ R) (x y : ι) : (fromBlocks a b c d).submatrix e.symm e.symm x y ∈ R := by sorry
