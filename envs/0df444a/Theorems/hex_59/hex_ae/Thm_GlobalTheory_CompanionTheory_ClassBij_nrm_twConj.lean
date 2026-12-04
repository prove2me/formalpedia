-- Prove2me | Theorems.hex_59.hex_ae.Thm_GlobalTheory_CompanionTheory_ClassBij_nrm_twConj
-- name    : GlobalTheory.CompanionTheory.ClassBij.nrm_twConj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:36:48.239481+00:00
-- url     : https://prove2.me/theorems/59ae069f-20d5-5e06-8d43-639d4d3698a4
-- title:
--   Class Bij: nrm tw Conj
-- statement:
--   The Class Bij construction uses the nrm tw Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwConjugateEquivalence.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwConjugateEquivalence.lean#L24-L26

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_78.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwConjugateEquivalence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open GlobalTheory.BCT PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj TwConjugate)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ClassBij
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.ClassBij.nrm_twConj (g d : GL (Fin n) E) : nrm (twConj (thetaE E n) g d) = g⁻¹ * nrm d * g := by sorry
