-- Prove2me | Theorems.hex_bf.hex_0d.Thm_GlobalTheory_CompanionTheory_QConjug_qConjOf_holds
-- name    : GlobalTheory.CompanionTheory.QConjug.qConjOf_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:38:03.634849+00:00
-- url     : https://prove2.me/theorems/bf0d0c7b-284c-5612-8585-3b33d1f5a9d2
-- title:
--   QConjug: q Conj Of holds
-- statement:
--   The QConjug construction uses the q Conj Of holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormaliserUnconj.lean#L44-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormaliserUnconj.lean#L44-L64

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_6f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormaliserUnconj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QConjug
variable {G : Type} [Group G]
variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSingletonClass G]

theorem GlobalTheory.CompanionTheory.QConjug.qConjOf_holds : QConjOf := by sorry
