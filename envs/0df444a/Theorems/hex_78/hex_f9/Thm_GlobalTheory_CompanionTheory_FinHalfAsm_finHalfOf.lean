-- Prove2me | Theorems.hex_78.hex_f9.Thm_GlobalTheory_CompanionTheory_FinHalfAsm_finHalfOf
-- name    : GlobalTheory.CompanionTheory.FinHalfAsm.finHalfOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:56:53.04337+00:00
-- url     : https://prove2.me/theorems/78f93a98-b2d8-574c-b7de-1c5cca3d8167
-- title:
--   Fin Half Asm: fin Half Of
-- statement:
--   The Fin Half Asm construction uses the fin Half Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteHalfOfTwist.lean#L54-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteHalfOfTwist.lean#L54-L85

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_ea.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteHalfOfTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinHalfAsm
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin

theorem GlobalTheory.CompanionTheory.FinHalfAsm.finHalfOf : FinHalfOf := by sorry
