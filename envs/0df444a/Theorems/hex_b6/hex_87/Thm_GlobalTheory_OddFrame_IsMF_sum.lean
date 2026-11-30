-- Prove2me | Theorems.hex_b6.hex_87.Thm_GlobalTheory_OddFrame_IsMF_sum
-- name    : GlobalTheory.OddFrame.IsMF.sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:24:40.606773+00:00
-- url     : https://prove2.me/theorems/b68718a4-7c8b-4b2b-9e1b-28c4cd84e31d
-- title:
--   Is MF: sum
-- statement:
--   The Is MF construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L100-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L100-L101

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

theorem GlobalTheory.OddFrame.IsMF.sum {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {ι : Type*} (t : Finset ι) {f : ι → ℍ → ℂ}
    (hf : ∀ i ∈ t, IsMF Γ k (f i)) : IsMF Γ k (∑ i ∈ t, f i) := by sorry
