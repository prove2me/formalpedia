-- Prove2me | Theorems.hex_4f.hex_50.Thm_GlobalTheory_CompanionTheory_CauchyUnit_pair_sum
-- name    : GlobalTheory.CompanionTheory.CauchyUnit.pair_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:40.526896+00:00
-- url     : https://prove2.me/theorems/4f5018d7-0ab1-5be4-8a51-984a84a3c6d0
-- title:
--   Cauchy Unit: pair sum
-- statement:
--   The Cauchy Unit construction uses the pair sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CauchyIdentitySchurGL3GL2.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CauchyIdentitySchurGL3GL2.lean#L38-L39

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_10.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CauchyIdentitySchurGL3GL2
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CauchyUnit

theorem GlobalTheory.CompanionTheory.CauchyUnit.pair_sum (m n : ℕ) : ∑ j, (![m + n, n] : Fin 2 → ℕ) j = m + 2 * n := by sorry
