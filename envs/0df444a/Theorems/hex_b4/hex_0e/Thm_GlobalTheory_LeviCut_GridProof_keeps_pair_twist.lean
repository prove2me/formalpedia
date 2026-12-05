-- Prove2me | Theorems.hex_b4.hex_0e.Thm_GlobalTheory_LeviCut_GridProof_keeps_pair_twist
-- name    : GlobalTheory.LeviCut.GridProof.keeps_pair_twist
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:45:49.194489+00:00
-- url     : https://prove2.me/theorems/b40e4351-ba69-5a3f-b7eb-f7144d38ab79
-- title:
--   Grid Proof: keeps pair twist
-- statement:
--   The Grid Proof construction uses the keeps pair twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L140-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L140-L152

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {N : ℕ} {D : ℕ → ℕ → Module.End ℚ W}

theorem GlobalTheory.LeviCut.GridProof.keeps_pair_twist (hD : GlRel N D) {K : ℕ} (hB : Bdd N (2 * K) D) (h2 : RankTwo) {k j : ℕ}
    (hkj : k + 1 < j) (hj : j < N) : Keeps (PZ N D k) (rootP D K (k + 1) j * rootP D K k j) := by sorry
