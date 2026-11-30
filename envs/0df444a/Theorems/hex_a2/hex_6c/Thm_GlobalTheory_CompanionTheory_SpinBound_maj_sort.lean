-- Prove2me | Theorems.hex_a2.hex_6c.Thm_GlobalTheory_CompanionTheory_SpinBound_maj_sort
-- name    : GlobalTheory.CompanionTheory.SpinBound.maj_sort
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:11:29.291154+00:00
-- url     : https://prove2.me/theorems/a26c2283-d6bf-536c-988e-916912cfaec0
-- title:
--   Spin Bound: maj sort
-- statement:
--   The Spin Bound construction uses the maj sort property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestTermLemmaReal.lean#L107-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestTermLemmaReal.lean#L107-L135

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

theorem GlobalTheory.CompanionTheory.SpinBound.maj_sort (c x : Fin n → ℝ) (hc : Antitone c) (hx : ∀ g, dot x g ≤ supp g) :
    ∀ g, dot (domC (c + x) - c) g ≤ supp g := by sorry
