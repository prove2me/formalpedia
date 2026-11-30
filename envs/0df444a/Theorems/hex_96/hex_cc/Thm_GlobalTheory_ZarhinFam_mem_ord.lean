-- Prove2me | Theorems.hex_96.hex_cc.Thm_GlobalTheory_ZarhinFam_mem_ord
-- name    : GlobalTheory.ZarhinFam.mem_ord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:43:40.326532+00:00
-- url     : https://prove2.me/theorems/96ccb0f0-c528-47d7-8550-5ce0ab69ceb9
-- title:
--   Zarhin Fam: mem ord
-- statement:
--   The Zarhin Fam construction uses the mem ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormMulTransposeMulFormInvMem.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormMulTransposeMulFormInvMem.lean#L58-L59

import Mathlib
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntMatrixTransposeMulEqSmulOne
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ZarhinFam

theorem GlobalTheory.ZarhinFam.mem_ord {d : ℕ} {N : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ} :
    N ∈ ord d ↔ ∀ i j, (d : ℤ) ∣ N (Sum.inr i) (Sum.inl j) := by sorry
