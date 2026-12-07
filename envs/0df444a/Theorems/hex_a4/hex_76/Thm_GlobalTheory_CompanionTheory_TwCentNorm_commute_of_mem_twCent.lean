-- Prove2me | Theorems.hex_a4.hex_76.Thm_GlobalTheory_CompanionTheory_TwCentNorm_commute_of_mem_twCent
-- name    : GlobalTheory.CompanionTheory.TwCentNorm.commute_of_mem_twCent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:34:04.092483+00:00
-- url     : https://prove2.me/theorems/a476fe68-deeb-5ede-b4d3-5a0afaf5f819
-- title:
--   Tw Cent Norm: commute of mem tw Cent
-- statement:
--   The Tw Cent Norm construction uses the commute of mem tw Cent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedCentralizerUnitaryIff.lean#L82-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedCentralizerUnitaryIff.lean#L82-L91

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_1a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGLMassFormula
import Definitions.hex_8e.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCentralizerUnitaryIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwCentNorm
open GlobalTheory.ClassParam (krylov)
open GlobalTheory.MassNorm
variable {R : Type} [CommRing R] {m : ℕ}

theorem GlobalTheory.CompanionTheory.TwCentNorm.commute_of_mem_twCent (c : R →+* R) (hc : ∀ x, c (c x) = x) (D g : GL (Fin m) R)
    (hg : g ∈ twCent (thetaGL m c) D) : g * (D * thetaGL m c D) = (D * thetaGL m c D) * g := by sorry
