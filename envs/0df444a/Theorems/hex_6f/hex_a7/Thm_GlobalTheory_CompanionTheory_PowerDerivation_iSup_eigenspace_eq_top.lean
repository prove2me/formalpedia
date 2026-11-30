-- Prove2me | Theorems.hex_6f.hex_a7.Thm_GlobalTheory_CompanionTheory_PowerDerivation_iSup_eigenspace_eq_top
-- name    : GlobalTheory.CompanionTheory.PowerDerivation.iSup_eigenspace_eq_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:19:39.440921+00:00
-- url     : https://prove2.me/theorems/6fa760ee-9cff-490b-b989-6fe56de0878b
-- title:
--   Power Derivation: i Sup eigenspace eq top
-- statement:
--   The Power Derivation construction uses the i Sup eigenspace eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MultiplicativeDerivationRank.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MultiplicativeDerivationRank.lean#L40-L50

import Mathlib
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PowerDerivation
open Polynomial

theorem GlobalTheory.CompanionTheory.PowerDerivation.iSup_eigenspace_eq_top (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] (R : Type) [AddCommGroup R] [Module k R] [Module.Finite k R]
    (T : Module.End k R) (h : ∀ a : R, (⇑T)^[p] a = T a) :
    ⨆ μ : k, T.eigenspace μ = ⊤ := by sorry
