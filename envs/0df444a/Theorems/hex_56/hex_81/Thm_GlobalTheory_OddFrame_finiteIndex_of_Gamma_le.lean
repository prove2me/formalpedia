-- Prove2me | Theorems.hex_56.hex_81.Thm_GlobalTheory_OddFrame_finiteIndex_of_Gamma_le
-- name    : GlobalTheory.OddFrame.finiteIndex_of_Gamma_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:40:10.865262+00:00
-- url     : https://prove2.me/theorems/5681e949-059d-53d7-ab8d-0c097c165c5f
-- title:
--   Odd Frame: finite Index of Gamma le
-- statement:
--   The Odd Frame construction uses the finite Index of Gamma le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L177-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L177-L180

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame

theorem GlobalTheory.OddFrame.finiteIndex_of_Gamma_le {M : ℕ} {Γ : Subgroup SL(2, ℤ)} (hM : 0 < M)
    (h : CongruenceSubgroup.Gamma M ≤ Γ) : Γ.FiniteIndex := by sorry
