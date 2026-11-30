-- Prove2me | Theorems.hex_93.hex_98.Thm_GlobalTheory_CompanionTheory_SatPow_IwFact_exists_fact
-- name    : GlobalTheory.CompanionTheory.SatPow.IwFact.exists_fact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:18:05.276158+00:00
-- url     : https://prove2.me/theorems/9398ed8f-2c0e-5ee1-b47c-389710e9d9a6
-- title:
--   Iw Fact: exists fact
-- statement:
--   The Iw Fact construction uses the exists fact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryIwahoriFactorization.lean#L129-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryIwahoriFactorization.lean#L129-L150

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_85.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow GlobalTheory.CompanionTheory.SatPow.IwFact
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SatPow.IwFact.exists_fact {M : Matrix (Fin n) (Fin n) L} (hM : IwM M) (k : ℕ) (hk : k ≤ n) :
    ∃ W N : Matrix (Fin n) (Fin n) L, UpI W ∧ IwM N ∧ M = W * N ∧
      ∀ a b : Fin n, a < b → n ≤ b.val + k → N a b = 0 := by sorry
