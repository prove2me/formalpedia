-- Prove2me | Theorems.hex_6e.hex_99.Thm_GlobalTheory_CompanionTheory_NormElem_DiagGL_mul
-- name    : GlobalTheory.CompanionTheory.NormElem.DiagGL.mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:51:21.102111+00:00
-- url     : https://prove2.me/theorems/6e9995ab-aebb-564a-bbb6-1f86bf805616
-- title:
--   Diag GL: mul
-- statement:
--   The Diag GL construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriOrbitalComparison.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriOrbitalComparison.lean#L38-L41

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_08.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriOrbitalComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormElem
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}

theorem GlobalTheory.CompanionTheory.NormElem.DiagGL.mul {g g' : GL (Fin n) F} (h : DiagGL g) (h' : DiagGL g') : DiagGL (g * g') := by sorry
