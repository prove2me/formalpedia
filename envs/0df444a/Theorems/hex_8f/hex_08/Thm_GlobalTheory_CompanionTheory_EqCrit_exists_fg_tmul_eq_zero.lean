-- Prove2me | Theorems.hex_8f.hex_08.Thm_GlobalTheory_CompanionTheory_EqCrit_exists_fg_tmul_eq_zero
-- name    : GlobalTheory.CompanionTheory.EqCrit.exists_fg_tmul_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:16:10.710502+00:00
-- url     : https://prove2.me/theorems/8f08c22b-9f20-5411-8638-971bcfeb2ab8
-- title:
--   Eq Crit: exists fg tmul eq zero
-- statement:
--   The Eq Crit construction uses the exists fg tmul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFgTmulEqZero.lean#L7-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFgTmulEqZero.lean#L7-L33

import Mathlib
import Definitions.hex_9c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFgTmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EqCrit

theorem GlobalTheory.CompanionTheory.EqCrit.exists_fg_tmul_eq_zero {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B]
    {Q : Type} [AddCommGroup Q] [Module A Q] (z : Q) (h : (1 : B) ⊗ₜ[A] z = 0) :
    ∃ (Q' : Submodule A Q) (hz : z ∈ Q'), Q'.FG ∧ (⟨z, hz⟩ : Q') ⊗ₜ[A] (1 : B) = 0 := by sorry
