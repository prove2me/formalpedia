-- Prove2me | Theorems.hex_af.hex_6f.Thm_GlobalTheory_CompanionTheory_WS_SchurTwo_monomial_mul_two
-- name    : GlobalTheory.CompanionTheory.WS.SchurTwo.monomial_mul_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:48.099858+00:00
-- url     : https://prove2.me/theorems/af6f9595-ba66-5a49-9923-8548ccc14e0a
-- title:
--   Schur Two: monomial mul two
-- statement:
--   The Schur Two construction uses the monomial mul two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchurPolynomialGL2Sum.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchurPolynomialGL2Sum.lean#L40-L45

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_60.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurPolynomialGL2Sum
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
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.SchurTwo
open GroundTheory.Automorphic.Spherical

theorem GlobalTheory.CompanionTheory.WS.SchurTwo.monomial_mul_two (a b c d : ℤ) :
    (monomial ![a, b] : LaurentRing 2) * monomial ![c, d] = monomial ![a + c, b + d] := by sorry
