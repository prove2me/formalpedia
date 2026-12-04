-- Prove2me | Theorems.hex_50.hex_b6.Thm_GlobalTheory_CompanionTheory_UMod_kron_pow
-- name    : GlobalTheory.CompanionTheory.UMod.kron_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:46.119404+00:00
-- url     : https://prove2.me/theorems/50b690c5-b7c8-57c7-935d-69c2ff1081ae
-- title:
--   UMod: kron pow
-- statement:
--   The UMod construction uses the kron pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L68-L72

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_c8.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryModelHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory.Rg.BcB.F.Eig
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UMod
variable {B : Type} [Fintype B] [DecidableEq B] {n : B → Type} [∀ w, Fintype (n w)]
  [∀ w, DecidableEq (n w)]

theorem GlobalTheory.CompanionTheory.UMod.kron_pow (M : ∀ w, Matrix (n w) (n w) ℂ) (k : ℕ) :
    kron M ^ k = kron fun w => M w ^ k := by sorry
