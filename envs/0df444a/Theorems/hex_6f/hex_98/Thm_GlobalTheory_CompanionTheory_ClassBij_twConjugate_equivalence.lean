-- Prove2me | Theorems.hex_6f.hex_98.Thm_GlobalTheory_CompanionTheory_ClassBij_twConjugate_equivalence
-- name    : GlobalTheory.CompanionTheory.ClassBij.twConjugate_equivalence
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:37:51.640834+00:00
-- url     : https://prove2.me/theorems/6f983864-24d0-5a2b-9d88-0cb1072ccc6e
-- title:
--   Class Bij: tw Conjugate equivalence
-- statement:
--   The Class Bij construction uses the tw Conjugate equivalence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwConjugateEquivalence.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwConjugateEquivalence.lean#L36-L45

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

theorem GlobalTheory.CompanionTheory.ClassBij.twConjugate_equivalence : Equivalence (TwConjugate (thetaE E n)) := by sorry
