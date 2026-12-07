-- Prove2me | Theorems.hex_d0.hex_db.Thm_GlobalTheory_CompanionTheory_CauchyUnit_pair_cast
-- name    : GlobalTheory.CompanionTheory.CauchyUnit.pair_cast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:49:46.930019+00:00
-- url     : https://prove2.me/theorems/d0dbf183-1e26-5e99-8af8-d4cad6e616a9
-- title:
--   Cauchy Unit: pair cast
-- statement:
--   The Cauchy Unit construction uses the pair cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CauchyIdentitySchurGL3GL2.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CauchyIdentitySchurGL3GL2.lean#L33-L36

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

theorem GlobalTheory.CompanionTheory.CauchyUnit.pair_cast (m n : ℕ) :
    (fun j : Fin 2 => (((![m + n, n] : Fin 2 → ℕ) j : ℕ) : ℤ)) = ![((m + n : ℕ) : ℤ), (n : ℤ)] := by sorry
