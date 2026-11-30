-- Prove2me | Theorems.hex_5f.hex_c9.Thm_GlobalTheory_OddFrame_IsCF_isMF
-- name    : GlobalTheory.OddFrame.IsCF.isMF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:01:29.994416+00:00
-- url     : https://prove2.me/theorems/5fc97fc3-00c2-4206-94ec-647896b926a1
-- title:
--   Is CF: is MF
-- statement:
--   The Is CF construction uses the is MF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L61-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L61-L61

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

theorem GlobalTheory.OddFrame.IsCF.isMF {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} (h : IsCF Γ k f) : IsMF Γ k f := by sorry
