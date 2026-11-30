-- Prove2me | Theorems.hex_b1.hex_b9.Thm_GlobalTheory_CompanionTheory_TorusCh_CyclicVector_exists_vector_annihilator_dvd
-- name    : GlobalTheory.CompanionTheory.TorusCh.CyclicVector.exists_vector_annihilator_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:25:57.073331+00:00
-- url     : https://prove2.me/theorems/b1b9ee15-c487-5e00-a560-8058cb3ca490
-- title:
--   Cyclic Vector: exists vector annihilator dvd
-- statement:
--   The Cyclic Vector construction uses the exists vector annihilator dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCyclicVectorOfSeparable.lean#L39-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCyclicVectorOfSeparable.lean#L39-L106

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_f1.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCyclicVectorOfSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh GlobalTheory.CompanionTheory.TorusCh.CyclicVector

theorem GlobalTheory.CompanionTheory.TorusCh.CyclicVector.exists_vector_annihilator_dvd {K : Type} [Field K] {n : ℕ}
    (γ : Matrix (Fin n) (Fin n) K) (hs : γ.charpoly.Separable) :
    ∃ v : Fin n → K, ∀ h : K[X], aeval γ h *ᵥ v = 0 → γ.charpoly ∣ h := by sorry
