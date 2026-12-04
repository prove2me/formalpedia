-- Prove2me | Theorems.hex_cf.hex_af.Thm_GlobalTheory_CompanionTheory_UMod_kron_mulVec
-- name    : GlobalTheory.CompanionTheory.UMod.kron_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:22.570621+00:00
-- url     : https://prove2.me/theorems/cfafd3ad-58d5-52d3-8c00-57d8117e976f
-- title:
--   UMod: kron mul Vec
-- statement:
--   The UMod construction uses the kron mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L80-L84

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

theorem GlobalTheory.CompanionTheory.UMod.kron_mulVec (M : ∀ w, Matrix (n w) (n w) ℂ) (a : ∀ w, n w → ℂ) (x : ∀ w, n w) :
    (kron M *ᵥ fun y => ∏ w, a w (y w)) x = ∏ w, (M w *ᵥ a w) (x w) := by sorry
