-- Prove2me | Theorems.hex_83.hex_eb.Thm_GlobalTheory_OddFrame_IsMF_eq_zero_of_neg
-- name    : GlobalTheory.OddFrame.IsMF.eq_zero_of_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:40:27.004798+00:00
-- url     : https://prove2.me/theorems/83eb00f6-e505-4544-9d27-2cf87f2f9495
-- title:
--   Is MF: eq zero of neg
-- statement:
--   The Is MF construction uses the eq zero of neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L182-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L182-L186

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

theorem GlobalTheory.OddFrame.IsMF.eq_zero_of_neg {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ} {f : ℍ → ℂ} (h : IsMF Γ k f)
    (hk : k < 0) : f = 0 := by sorry
