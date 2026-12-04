-- Prove2me | Theorems.hex_a5.hex_7e.Thm_GlobalTheory_CompanionTheory_TwistCent_nontrivial_finiteAdeles
-- name    : GlobalTheory.CompanionTheory.TwistCent.nontrivial_finiteAdeles
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:37:37.915415+00:00
-- url     : https://prove2.me/theorems/a57e63c8-9928-5e7e-8639-9afc82fa5b2e
-- title:
--   Twist Cent: nontrivial finite Adeles
-- statement:
--   The Twist Cent construction uses the nontrivial finite Adeles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NontrivialFiniteAdeles.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NontrivialFiniteAdeles.lean#L39-L43

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialFiniteAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwistCent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.TwistCent.nontrivial_finiteAdeles : Nontrivial (Af E) := by sorry
