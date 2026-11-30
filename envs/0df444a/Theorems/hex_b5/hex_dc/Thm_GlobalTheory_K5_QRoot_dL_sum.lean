-- Prove2me | Theorems.hex_b5.hex_dc.Thm_GlobalTheory_K5_QRoot_dL_sum
-- name    : GlobalTheory.K5.QRoot.dL_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:45:00.764525+00:00
-- url     : https://prove2.me/theorems/b5dc32be-14a1-42ed-8c78-cf8e687d18d9
-- title:
--   QRoot: d L sum
-- statement:
--   The QRoot construction uses the d L sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReparametrizationByTowerParameter.lean#L97-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReparametrizationByTowerParameter.lean#L97-L121

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)

theorem GlobalTheory.K5.QRoot.dL_sum (b : ℕ → Lau p) (j : ℕ) (hj : j < p ^ n) :
    dL p n j (∑ k ∈ Finset.range (p ^ n), vL p n (b k) * HahnSeries.single (k : ℤ) (1 : ℤ_[p])) = b j := by sorry
