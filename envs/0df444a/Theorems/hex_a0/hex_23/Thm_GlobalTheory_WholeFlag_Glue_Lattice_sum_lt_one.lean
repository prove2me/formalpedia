-- Prove2me | Theorems.hex_a0.hex_23.Thm_GlobalTheory_WholeFlag_Glue_Lattice_sum_lt_one
-- name    : GlobalTheory.WholeFlag.Glue.Lattice.sum_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:20:15.671718+00:00
-- url     : https://prove2.me/theorems/a023e5f6-e477-51c6-ab9d-ea2a4ed71295
-- title:
--   Lattice: sum lt one
-- statement:
--   The Lattice construction uses the sum lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompareFrames.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompareFrames.lean#L34-L43

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_e9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompareFrames
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue GlobalTheory.WholeFlag.Glue.Lattice
variable {K : Type} [Field K]

theorem GlobalTheory.WholeFlag.Glue.Lattice.sum_lt_one (w : AbsoluteValue K ℝ) (O : ValuationSubring K) (hO : ∀ x, x ∈ O ↔ w x ≤ 1) {ι : Type}
    (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, w (f i) < 1) : w (∑ i ∈ s, f i) < 1 := by sorry
