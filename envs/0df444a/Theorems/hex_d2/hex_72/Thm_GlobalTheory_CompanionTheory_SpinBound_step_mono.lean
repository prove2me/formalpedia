-- Prove2me | Theorems.hex_d2.hex_72.Thm_GlobalTheory_CompanionTheory_SpinBound_step_mono
-- name    : GlobalTheory.CompanionTheory.SpinBound.step_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:28:59.018869+00:00
-- url     : https://prove2.me/theorems/d27276b9-8d5c-4f6d-acbb-b58159c32700
-- title:
--   Spin Bound: step mono
-- statement:
--   The Spin Bound construction uses the step mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestTermLemmaReal.lean#L169-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestTermLemmaReal.lean#L169-L183

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ExpansionTerms
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealCompression
import Definitions.hex_5a.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignAntisymmetric
import Definitions.hex_50.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestTermLemmaReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SpinBound
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (dot)
open GlobalTheory.CompanionTheory.RealMult.Short
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SpinBound.step_mono (p : Fin n → ℕ) (hs : ∀ a b : Fin n, (b : ℕ) = a + 1 → p a ≤ p b + 1) :
    ∀ (d : ℕ) (a c : Fin n), (c : ℕ) = a + d → (a : ℕ) + p a ≤ c + p c := by sorry
