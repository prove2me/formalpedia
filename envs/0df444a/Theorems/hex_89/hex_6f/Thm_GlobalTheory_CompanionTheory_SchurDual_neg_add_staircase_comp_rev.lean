-- Prove2me | Theorems.hex_89.hex_6f.Thm_GlobalTheory_CompanionTheory_SchurDual_neg_add_staircase_comp_rev
-- name    : GlobalTheory.CompanionTheory.SchurDual.neg_add_staircase_comp_rev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:54:00.888481+00:00
-- url     : https://prove2.me/theorems/896f24ab-2a23-525d-86e2-3b025823f5d2
-- title:
--   Schur Dual: neg add staircase comp rev
-- statement:
--   The Schur Dual construction uses the neg add staircase comp rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchurInverseEqReversedNeg.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchurInverseEqReversedNeg.lean#L59-L65

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_a1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurInverseEqReversedNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SchurDual
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SchurDual.neg_add_staircase_comp_rev (l : Fin n → ℤ) :
    (-(l + staircase n)) ∘ Fin.rev =
      ((fun i => -l (Fin.rev i)) + staircase n) + fun _ => (1 - (n : ℤ)) := by sorry
