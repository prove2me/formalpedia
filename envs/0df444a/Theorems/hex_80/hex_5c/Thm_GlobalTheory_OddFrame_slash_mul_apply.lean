-- Prove2me | Theorems.hex_80.hex_5c.Thm_GlobalTheory_OddFrame_slash_mul_apply
-- name    : GlobalTheory.OddFrame.slash_mul_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:36:06.507275+00:00
-- url     : https://prove2.me/theorems/805c0e1c-b320-430c-b094-37568375d85e
-- title:
--   Odd Frame: slash mul apply
-- statement:
--   The Odd Frame construction uses the slash mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L57-L59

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

theorem GlobalTheory.OddFrame.slash_mul_apply (k : ℤ) (f : ℍ → ℂ) (x y : SL(2, ℤ)) (τ : ℍ) :
    (f ∣[k] (x * y)) τ = (f ∣[k] x) (y • τ) * denom (y : GL (Fin 2) ℝ) τ ^ (-k) := by sorry
